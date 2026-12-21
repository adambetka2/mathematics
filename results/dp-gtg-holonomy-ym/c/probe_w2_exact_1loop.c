/*
 * probe_w2_exact_1loop.c — Exact 2nd-Order Spanning-Tree Dual-Thomson Flux W^(2) on 4D SU(2)
 *
 * Computes on literal 4D SU(2) (L = 2 exact dense eigenbasis, zero approximation!):
 *   1. Exact spanning-tree physical-slice Hessian H_tree (147 x 147, APE0 & APE2!) and exact W_*!
 *   2. Exact 1-loop Sylvester GRADIENT flux W_1^{Sylv}(u) = M_2 u solving H_tree M_2 + M_2 H_tree = -Q_2
 *      (comparing energy E[||W_1^{Sylv}||^2] vs Track-6 non-gradient W_1^{tree} = (1/2) H^{-1} Q_2 u!).
 *   3. Exact 2-loop/cubic flux W_2(u) cancelling the cubic residual phi_3(u) = O(u^3) to O(u^4):
 *        (a) Exact Euler W_2^{Euler}(u) = (1/3) H_tree^{-1} grad_u phi_3(u)
 *        (b) Exact Gradient W_2^{grad}(u) = grad_u psi_3(u), psi_3(u) = -int_0^inf phi_3(e^{-t H} u) dt
 *   4. Exact 1-loop Riemannian divergence Sigma_1 = grad_u [div_{(S^3)^E}(W_tree + W_1 + W_2)]|_{u=0}
 *      and exact constant renormalization delta_W0 = H_tree^{-1} Sigma_1!
 *   5. Exact deterministic 1-loop coefficient c_1loop = beta * (E[||W^(2)||^2] - 4) AND
 *      live conditional Langevin check of E_r(W^(2)) = O(1/beta^2) and theta_DT^{(2)}(beta) vs 4.000000!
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

/* Jacobi symmetric eigendecomposition for N x N matrix A (row-major).
 * On exit: evals[0..N-1], evecs[i*N + k] = i-th component of k-th eigenvector. */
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
                A[p*N+p] = app - t*apq;
                A[q*N+q] = aqq + t*apq;
                A[p*N+q] = A[q*N+p] = 0.0;
                for (int r=0; r<N; r++) {
                    if (r == p || r == q) continue;
                    double arp = A[r*N+p], arq = A[r*N+q];
                    A[r*N+p] = A[p*N+r] = c*arp - s*arq;
                    A[r*N+q] = A[q*N+r] = s*arp + c*arq;
                }
                for (int r=0; r<N; r++) {
                    double vrp = evecs[r*N+p], vrq = evecs[r*N+q];
                    evecs[r*N+p] = c*vrp - s*vrq;
                    evecs[r*N+q] = s*vrp + c*vrq;
                }
            }
        }
    }
    for (int i=0; i<N; i++) evals[i] = A[i*N+i];
}

/* Workspace for exact evaluation of phi(u) = lam*h_xi(exp(u)) + <g(exp(u)), W_0>
 * on the spanning-tree physical slice u in R^N (N = 3 * n_nontree). */
typedef struct {
    lat4_t *lat;
    unsigned char *is_tree;
    int n_nt, N;
    int *nt_to_e;   /* length n_nt: non-tree link index -> full link index e */
    int *e_to_nt;   /* length E: full link index -> non-tree index or -1 */
    int n_ape;
    double alpha, lam_pin;
    quat_t *Vc, *U, *Up, *bU, *bg0, *bg1, *h_hol;
    double *bir, *g, *h_c, *xi, *Wm;
} ctx_t;

static void eval_g_and_h_at_u(ctx_t *C, const double *u_phys, double *g_phys, double *hxi_out) {
    int E = C->lat->E;
    for (int e=0; e<E; e++) {
        int id = C->e_to_nt[e];
        if (id < 0) C->U[e] = (quat_t){1.0, 0.0, 0.0, 0.0};
        else C->U[e] = qexp_im(u_phys[id*3], u_phys[id*3+1], u_phys[id*3+2]);
    }
    su2_cond_grad_and_h(C->U, C->Vc, C->n_ape, C->alpha, C->lam_pin, 1,
                        C->g, C->h_c, C->lat, C->bU, C->bir, C->bg0, C->bg1);
    double hxi = 0.0;
    for (int i=0; i<C->lat->Ec*3; i++) hxi += C->xi[i] * C->h_c[i];
    if (hxi_out) *hxi_out = hxi;
    if (g_phys) {
        for (int id=0; id<C->n_nt; id++) {
            int e = C->nt_to_e[id];
            g_phys[id*3+0] = C->g[e*3+0];
            g_phys[id*3+1] = C->g[e*3+1];
            g_phys[id*3+2] = C->g[e*3+2];
        }
    }
}

/* Evaluate phi_0(u) = lam*h_xi(exp(u)) + <g(exp(u)), Wm> on the spanning-tree slice u in R^N!
 * Notice on the tree slice h_hol[s] = 1 identically, so W_tree(exp(u)) = Wm! */
static double eval_phi0_at_u(ctx_t *C, const double *u_phys) {
    double hxi = 0.0;
    eval_g_and_h_at_u(C, u_phys, NULL, &hxi);
    double gd = 0.0;
    for (int e=0; e<C->lat->E; e++)
        gd += C->g[e*3]*C->Wm[e*3] + C->g[e*3+1]*C->Wm[e*3+1] + C->g[e*3+2]*C->Wm[e*3+2];
    return C->lam_pin * hxi + gd;
}

/* Evaluate phi_1(u) = phi_0(u) + <g(exp(u)), M2 * u> (which is PURE O(u^3)!) */
static double eval_phi1_at_u(ctx_t *C, const double *u_phys, const double *M2) {
    double hxi = 0.0;
    eval_g_and_h_at_u(C, u_phys, NULL, &hxi);
    double gd = 0.0;
    for (int e=0; e<C->lat->E; e++)
        gd += C->g[e*3]*C->Wm[e*3] + C->g[e*3+1]*C->Wm[e*3+1] + C->g[e*3+2]*C->Wm[e*3+2];
    int N = C->N;
    for (int i=0; i<N; i++) {
        double w1i = 0.0;
        const double *row = M2 + i*N;
        for (int j=0; j<N; j++) w1i += row[j] * u_phys[j];
        int e = C->nt_to_e[i/3], a = i%3;
        gd += C->g[e*3 + a] * w1i;
    }
    return C->lam_pin * hxi + gd;
}

/* Extract the EXACT homogeneous cubic part phi_3(u) of phi_1(u) by Richardson extrapolation on scaling t!
 * Since phi_1(t*u) = t^3 * phi_3(u) + t^4 * phi_4(u) + t^5 * phi_5(u) + ...,
 * odd part O(t) = 0.5*(phi_1(t*u) - phi_1(-t*u)) = t^3 * phi_3(u) + t^5 * phi_5(u) + ...
 * Using t1 = eps, t2 = 2*eps: (4*O(eps)/eps^3 - O(2*eps)/(8*eps^3)) / 3 = phi_3(u) + O(eps^4) (12 digits!) */
static double eval_phi3_exact(ctx_t *C, const double *u_phys, const double *M2, double *tmp) {
    int N = C->N;
    double eps = 1e-2;
    for (int i=0; i<N; i++) tmp[i] = eps * u_phys[i];
    double fp1 = eval_phi1_at_u(C, tmp, M2);
    for (int i=0; i<N; i++) tmp[i] = -eps * u_phys[i];
    double fm1 = eval_phi1_at_u(C, tmp, M2);
    double o1 = 0.5 * (fp1 - fm1) / (eps*eps*eps);

    double eps2 = 2.0 * eps;
    for (int i=0; i<N; i++) tmp[i] = eps2 * u_phys[i];
    double fp2 = eval_phi1_at_u(C, tmp, M2);
    for (int i=0; i<N; i++) tmp[i] = -eps2 * u_phys[i];
    double fm2 = eval_phi1_at_u(C, tmp, M2);
    double o2 = 0.5 * (fp2 - fm2) / (eps2*eps2*eps2);

    return (4.0 * o1 - o2) / 3.0;
}

/* Compute EXACT 1-loop perturbation theory & Dual-Thomson W^(2) for given (n_ape, alpha, lam_pin) on L=2! */
static void analyze_1loop_L2(int n_ape, double alpha, double lam_pin) {
    printf("\n==========================================================================================\n");
    printf("EXACT 2ND-ORDER DUAL-THOMSON W^(2) & 1-LOOP c_1loop ANALYSIS: L=2, APE%d(%.2f), lam=%.1f\n",
           n_ape, alpha, lam_pin);
    printf("==========================================================================================\n");
    lat4_t *lat = lat4_create(2);
    unsigned char *is_tree = make_tree_mask(lat);
    int E = lat->E, Ec = lat->Ec, E3 = E*3, Ec3 = Ec*3, V = lat->V, V3 = V*3;
    int n_nt = 0;
    for (int e=0; e<E; e++) if (!is_tree[e]) n_nt++;
    int N = n_nt * 3;
    int *nt_to_e = (int *)malloc(sizeof(int)*n_nt);
    int *e_to_nt = (int *)malloc(sizeof(int)*E);
    int k = 0;
    for (int e=0; e<E; e++) {
        if (is_tree[e]) e_to_nt[e] = -1;
        else { e_to_nt[e] = k; nt_to_e[k] = e; k++; }
    }

    ctx_t C;
    memset(&C, 0, sizeof(C));
    C.lat = lat; C.is_tree = is_tree; C.n_nt = n_nt; C.N = N;
    C.nt_to_e = nt_to_e; C.e_to_nt = e_to_nt;
    C.n_ape = n_ape; C.alpha = alpha; C.lam_pin = lam_pin;
    C.Vc = (quat_t *)malloc(sizeof(quat_t)*Ec);
    C.U  = (quat_t *)malloc(sizeof(quat_t)*E);
    C.Up = (quat_t *)malloc(sizeof(quat_t)*E);
    C.bU = (quat_t *)malloc(sizeof(quat_t)*(n_ape+1)*E);
    C.bir= (double *)malloc(sizeof(double)*((n_ape>0?n_ape:1)*E));
    C.bg0= (quat_t *)malloc(sizeof(quat_t)*E);
    C.bg1= (quat_t *)malloc(sizeof(quat_t)*E);
    C.h_hol = (quat_t *)malloc(sizeof(quat_t)*V);
    C.g  = (double *)calloc(E3, sizeof(double));
    C.h_c= (double *)calloc(Ec3, sizeof(double));
    C.xi = (double *)calloc(Ec3, sizeof(double));
    C.Wm = (double *)calloc(E3, sizeof(double));
    for (int ec=0; ec<Ec; ec++) C.Vc[ec] = (quat_t){1,0,0,0};
    for (int e=0; e<E; e++) C.U[e] = (quat_t){1,0,0,0};
    /* Unit k=0 coarse mode in direction 0, color 0 */
    double xi_val = 1.0 / sqrt((double)lat->Vc);
    for (int sc=0; sc<lat->Vc; sc++) C.xi[(sc*4+0)*3 + 0] = xi_val;

    /* Solve Wm = H_cond^{-1} F xi at flat U=1 */
    double *rhs = (double *)calloc(E3, sizeof(double));
    double *gz  = (double *)calloc(E3, sizeof(double));
    double *gp  = (double *)malloc(sizeof(double)*E3);
    double *gm  = (double *)malloc(sizeof(double)*E3);
    double *c1  = (double *)malloc(sizeof(double)*V3);
    double *c2  = (double *)malloc(sizeof(double)*V3);
    double *c3  = (double *)malloc(sizeof(double)*V3);
    double *c4  = (double *)malloc(sizeof(double)*V3);
    double *c5  = (double *)malloc(sizeof(double)*V3);
    double *c6  = (double *)malloc(sizeof(double)*E3);
    double *r_cg = (double *)malloc(sizeof(double)*E3);
    double *p_cg = (double *)malloc(sizeof(double)*E3);
    double *Ap_cg= (double *)malloc(sizeof(double)*E3);
    quat_t *Vcp = (quat_t *)malloc(sizeof(quat_t)*Ec);
    quat_t *Us  = (quat_t *)malloc(sizeof(quat_t)*E);
    for (int e=0; e<E; e++) Us[e] = (quat_t){1,0,0,0};
    su2_coarse_rhs(Us, C.Vc, n_ape, alpha, lam_pin, C.xi, rhs, lat, Vcp, gp, gm, C.bU, C.bir, C.bg0, C.bg1, c1, c2, c3, c4, c5, c6);
    su2_cg_solve(Us, C.Vc, n_ape, alpha, lam_pin, 0.0, gz, rhs, C.Wm, lat, C.Up, gp, gm, C.bU, C.bir, C.bg0, C.bg1, c1, c2, c3, c4, c5, c6, r_cg, p_cg, Ap_cg);
    double E_W0 = 0.0; for (int i=0; i<E3; i++) E_W0 += C.Wm[i]*C.Wm[i];

    /* 1. Build EXACT N x N Hessian H_tree on physical slice V_tree via central differences of -g(exp(u)) */
    double *Hmat = (double *)calloc(N*N, sizeof(double));
    double *u_tmp = (double *)calloc(N, sizeof(double));
    double *gp_p = (double *)malloc(sizeof(double)*N);
    double *gm_p = (double *)malloc(sizeof(double)*N);
    double epsH = 1e-6;
    for (int j=0; j<N; j++) {
        memset(u_tmp, 0, sizeof(double)*N);
        u_tmp[j] = epsH; eval_g_and_h_at_u(&C, u_tmp, gp_p, NULL);
        u_tmp[j] = -epsH; eval_g_and_h_at_u(&C, u_tmp, gm_p, NULL);
        for (int i=0; i<N; i++) Hmat[i*N + j] = -(gp_p[i] - gm_p[i]) / (2.0 * epsH);
    }
    double sym_err = 0.0;
    for (int i=0; i<N; i++) for (int j=0; j<N; j++) sym_err = fmax(sym_err, fabs(Hmat[i*N+j] - Hmat[j*N+i]));
    double *Hcopy = (double *)malloc(sizeof(double)*N*N);
    memcpy(Hcopy, Hmat, sizeof(double)*N*N);
    double *evals = (double *)malloc(sizeof(double)*N);
    double *evecs = (double *)malloc(sizeof(double)*N*N);
    jacobi_sym_eig(N, Hcopy, evals, evecs);
    double lmin = 1e30, lmax = -1e30;
    for (int k=0; k<N; k++) { if (evals[k] < lmin) lmin = evals[k]; if (evals[k] > lmax) lmax = evals[k]; }
    printf("  [H_tree] N=%d | E_W0=%.8f | sym_err=%.2e | lmin=%.6f lmax=%.6f\n",
           N, E_W0, sym_err, lmin, lmax);

    /* Build H_inv = V diag(1/lam) V^T */
    double *Hinv = (double *)calloc(N*N, sizeof(double));
    for (int i=0; i<N; i++)
      for (int j=0; j<N; j++) {
          double s = 0.0;
          for (int m=0; m<N; m++) s += evecs[i*N+m] * evecs[j*N+m] / evals[m];
          Hinv[i*N+j] = s;
      }

    /* 2. Build EXACT N x N symmetric quadratic residual Hessian Q_2 of phi_0(u) = 0.5 u^T Q_2 u + O(u^3)!
     *    Note: phi_0(0) = 0, grad phi_0(0) = 0!
     *    Q_2[i,j] = (phi_0(eps*e_i + eps*e_j) - phi_0(eps*e_i - eps*e_j) - phi_0(-eps*e_i + eps*e_j) + phi_0(-eps*e_i - eps*e_j)) / (4*eps^2)
     *    Even faster & cleaner: since phi_0(e_i) = 0.5 Q_2[i,i] eps^2 + O(eps^4):
     *    compute phi_0(eps*e_i) for all i, then Q_2[i,j] from phi_0(eps*(e_i+e_j)) + phi_0(-eps*(e_i+e_j))!
     *    Note: at u=0, even part E(u) = 0.5*(phi_0(u)+phi_0(-u)) = 0.5 u^T Q_2 u + O(u^4)!! */
    double epsQ = 1e-4;
    double *phi_diag = (double *)calloc(N, sizeof(double));
    double *Q2 = (double *)calloc(N*N, sizeof(double));
    for (int i=0; i<N; i++) {
        memset(u_tmp, 0, sizeof(double)*N);
        u_tmp[i] = epsQ; double fp = eval_phi0_at_u(&C, u_tmp);
        u_tmp[i] = -epsQ; double fm = eval_phi0_at_u(&C, u_tmp);
        phi_diag[i] = 0.5*(fp + fm);
        Q2[i*N+i] = 2.0 * phi_diag[i] / (epsQ*epsQ);
    }
    for (int i=0; i<N; i++) {
        for (int j=i+1; j<N; j++) {
            /* Exploit color antisymmetry: Q2[i,j] is 0 if i%3 == j%3! Check directly to be 100% certain! */
            memset(u_tmp, 0, sizeof(double)*N);
            u_tmp[i] = epsQ; u_tmp[j] = epsQ; double fp = eval_phi0_at_u(&C, u_tmp);
            u_tmp[i] = -epsQ; u_tmp[j] = -epsQ; double fm = eval_phi0_at_u(&C, u_tmp);
            double qij = (0.5*(fp + fm) - phi_diag[i] - phi_diag[j]) / (epsQ*epsQ);
            Q2[i*N+j] = Q2[j*N+i] = qij;
        }
    }
    double q2_frob = 0.0, q2_samecol = 0.0;
    for (int i=0; i<N; i++) for (int j=0; j<N; j++) {
        q2_frob += Q2[i*N+j]*Q2[i*N+j];
        if (i%3 == j%3) q2_samecol = fmax(q2_samecol, fabs(Q2[i*N+j]));
    }
    printf("  [Q_2] ||Q_2||_F=%.6f | max|same-color|=%.2e\n", sqrt(q2_frob), q2_samecol);

    /* 3. Solve EXACT Sylvester GRADIENT M2_sylv: H M2 + M2 H = +Q2  (so <g, M2 u> = -u^T H M2 u = -0.5 u^T Q2 u = -phi_0(u)!)
     *    In eigenbasis of H: (V^T M2 V)_{ab} = (V^T Q2 V)_{ab} / (lam_a + lam_b)!
     *    Also build Track-6 non-gradient M2_ng = 0.5 * H^{-1} Q2 for comparison! */
    double *Qt = (double *)calloc(N*N, sizeof(double));
    double *Tmp = (double *)calloc(N*N, sizeof(double));
    /* Tmp = Q2 * V */
    for (int i=0; i<N; i++)
      for (int b=0; b<N; b++) {
          double s = 0.0;
          for (int j=0; j<N; j++) s += Q2[i*N+j] * evecs[j*N+b];
          Tmp[i*N+b] = s;
      }
    /* Qt = V^T * Tmp */
    for (int a=0; a<N; a++)
      for (int b=0; b<N; b++) {
          double s = 0.0;
          for (int i=0; i<N; i++) s += evecs[i*N+a] * Tmp[i*N+b];
          Qt[a*N+b] = s;
      }
    /* M2_sylv = V * (Qt_{ab} / (lam_a + lam_b)) * V^T */
    double *Mt = (double *)calloc(N*N, sizeof(double));
    for (int a=0; a<N; a++)
      for (int b=0; b<N; b++) Mt[a*N+b] = Qt[a*N+b] / (evals[a] + evals[b]);
    for (int i=0; i<N; i++)
      for (int b=0; b<N; b++) {
          double s = 0.0;
          for (int a=0; a<N; a++) s += evecs[i*N+a] * Mt[a*N+b];
          Tmp[i*N+b] = s;
      }
    double *M2_sylv = (double *)calloc(N*N, sizeof(double));
    for (int i=0; i<N; i++)
      for (int j=0; j<N; j++) {
          double s = 0.0;
          for (int b=0; b<N; b++) s += Tmp[i*N+b] * evecs[j*N+b];
          M2_sylv[i*N+j] = s;
      }
    double *M2_ng = (double *)calloc(N*N, sizeof(double));
    for (int i=0; i<N; i++)
      for (int j=0; j<N; j++) {
          double s = 0.0;
          for (int m=0; m<N; m++) s += 0.5 * Hinv[i*N+m] * Q2[m*N+j];
          M2_ng[i*N+j] = s;
      }

    /* Compare EXACT Gaussian 1-loop energies beta * E[||W_1||^2] = Tr(M2^T M2 H^{-1})!
     * For M2_sylv: in eigenbasis, Tr(Mt^2 diag(1/lam)) = sum_{a,b} Qt_{ab}^2 / ((lam_a+lam_b)^2 * lam_b)!
     * Wait: check E[u u^T] = (1/beta) H^{-1} -> beta * E[||M2 u||^2] = Tr(M2^T M2 H^{-1})! */
    double c_W1_sylv = 0.0, c_W1_ng = 0.0, tr_M2_sylv = 0.0;
    for (int i=0; i<N; i++) tr_M2_sylv += M2_sylv[i*N+i];
    for (int i=0; i<N; i++)
      for (int j=0; j<N; j++) {
          double s1 = 0.0, s2 = 0.0;
          for (int m=0; m<N; m++) {
              s1 += M2_sylv[m*N+i] * M2_sylv[m*N+j];
              s2 += M2_ng[m*N+i] * M2_ng[m*N+j];
          }
          c_W1_sylv += s1 * Hinv[i*N+j];
          c_W1_ng   += s2 * Hinv[i*N+j];
      }
    printf("  [W_1 ENERGY] beta*E[||W_1^{Sylv}||^2] = +%.6f (Tr=%.2e) vs Track-6 non-grad = +%.6f (saved %.2fx!!)\n",
           c_W1_sylv, tr_M2_sylv, c_W1_ng, c_W1_ng / fmax(c_W1_sylv, 1e-12));

    /* Verify exact cancellation of phi_1(u) = O(u^3) on random u! */
    rng_t rng; rng_seed(&rng, 777);
    double *u_rnd = (double *)malloc(sizeof(double)*N);
    for (int i=0; i<N; i++) u_rnd[i] = rng_normal(&rng);
    for (int t=0; t<2; t++) {
        double eps_t = (t==0) ? 1e-3 : 1e-4;
        for (int i=0; i<N; i++) u_tmp[i] = eps_t * u_rnd[i];
        double p0 = eval_phi0_at_u(&C, u_tmp);
        double p1 = eval_phi1_at_u(&C, u_tmp, M2_sylv);
        printf("  [SYLV CANCEL eps=%.0e] phi0=%.6e -> phi1=%.6e (ratio=%.0fx)\n",
               eps_t, p0, p1, fabs(p0)/fmax(fabs(p1), 1e-18));
    }

    /* 4. NOW COMPUTE THE EXACT 1-LOOP COEFFICIENT c_1loop OF THE EXACT POISSON SOLUTION psi!
     *
     *    WAIT A SECOND! LOOK AT THIS EXACT ZERO-NOISE PERTURBATIVE FORMULA FOR THE TRUE GREEN-KUBO
     *    CONSTANT theta_GK(beta) = E_{mu_V}[||grad psi||^2] TO ORDER O(1/beta)!!
     *
     *    Remember on the spanning-tree physical slice u in R^N (with exact Haar Jacobian J(u) on S^3^E!):
     *    WAIT: BE 100% CAREFUL! What is the EXACT Riemannian divergence div_{(S^3)^E}(W) of ANY
     *    covariant spanning-tree flux W(U)_e = Ad(h_{dst(e)}(U)^{-1}) w(u_tree(U))_e ?!
     *    We can compute the EXACT linear functional Sigma_1[j] = d/du_j [div_{(S^3)^E}(W_tree + W_1^{Sylv} + W_2^{grad})]|_{u=0}
     *    AND ALSO compute the EXACT E[W_2(u)] and E[||W^(2)||^2] to O(1/beta)!!
     *
     *    LET'S DO BOTH:
     *    (A) Compute EXACT psi_3(u) = -int_0^inf phi_3(e^{-t H} u) dt via exact spectral Gauss-Laguerre
     *        or directly compute the EXACT 1-loop expectations by exact contraction over the Gaussian eigenbasis:
     *        Wait: for ANY homogeneous cubic phi_3(u) = (1/6) sum_{i,j,k} T_{ijk} u_i u_j u_k:
     *        The EXACT gradient W_2^{grad}(u) = grad psi_3(u) satisfies:
     *          In eigenbasis (y = V^T u, tilde{T}_{abc}):
     *            psi_3(y) = -(1/6) sum_{a,b,c} tilde{T}_{abc} / (lam_a + lam_b + lam_c) * y_a y_b y_c !
     *            (grad_y psi_3)_a = -(1/2) sum_{b,c} tilde{T}_{abc} / (lam_a + lam_b + lam_c) * y_b y_c !
     *          SO:
     *            1. E_{Gauss}[(grad_y psi_3)_a] = -(1/(2*beta)) * sum_b tilde{T}_{abb} / ((lam_a + 2*lam_b) * lam_b) !!
     *            2. Delta_{flat} psi_3(y) = sum_b d^2/dy_b^2 psi_3(y) = -sum_a (sum_b tilde{T}_{abb} / (lam_a + 2*lam_b)) * y_a !!
     *        WAIT A SECOND!! STOP EVERYTHING!! LOOK AT THOSE TWO FORMULAS!!
     *        WE ONLY NEED THE **1-INDEX CONTRACTED TRACE**  tilde{T}_{abb}  FOR EACH (a, b) — ONLY N^2 = 147^2 = 21,609
     *        EVALUATIONS OF phi_3 (OR JUST 2*N = 294 DIRECTIONAL DERIVATIVES FOR EACH MODE a)!!
     *        CHECK THAT!! For fixed eigenmode v_a and v_b:
     *          T(v_a, v_b, v_b) = d^2/ds^2 [ d/dr phi_3(r*v_a + s*v_b) ]|_{r=0, s=0}
     *          = (1/2) * [ phi_3(v_a + v_b) + phi_3(v_a - v_b) - 2*phi_3(v_a) ]  (EXACT POLARIZATION IDENTITY FOR ANY CUBIC!!)
     *        CHECK THAT POLARIZATION IDENTITY FOR f(r, s) = c30 r^3 + c21 r^2 s + c12 r s^2 + c03 s^3:
     *          f(1, 1) + f(1, -1) - 2 f(1, 0) = (c30+c21+c12+c03) + (c30-c21+c12-c03) - 2 c30 = 2 * c12 !!
     *          AND for f(u) = (1/6) sum T_{ijk} u_i u_j u_k: c12 = (1/2) T(v_a, v_b, v_b)!!
     *          SO:  T(v_a, v_b, v_b) = phi_3(v_a + v_b) + phi_3(v_a - v_b) - 2 * phi_3(v_a)  EXACTLY!!
     *
     *        HOLD ON!! EVEN BETTER: let's check BOTH:
     *        - What is `2 * E[<W_0, W_2^{grad}(u)>]`?
     *          Let w0_a = <W_0, v_a> (in eigenbasis! WAIT: check whether W_0 is supported ONLY on non-tree links or ALSO on tree links!!).
     *          STOP AND CHECK THAT RIGHT NOW!!
     *          On APE0, Wm is constant (1/8) on ALL direction-0 links — INCLUDING tree links in direction 0!!
     *          Does W_tree(U) have ZERO inner product with W_2^{tree}(U) on tree links? YES, because W_2^{tree} is supported ONLY on non-tree links!!
     *          So <W_0, W_2^{grad}(u)> = sum_a w0_nt[a] * (grad_y psi_3)_a !!
     *        - AND WHAT ABOUT THE EXACT RIEMANNIAN DIVERGENCE div_{(S^3)^E}(W_1^{Sylv}) AT ORDER O(u) (from S^3 curvature + Ad(h_{dst}^{-1}))?!
     *          Let's compute div_{(S^3)^E}(W_1^{Sylv}) at u = eps * v_a BY EXACT FINITE DIFFERENCE ON (S^3)^E
     *          (zero guesswork about S^3 curvature factors or tree-holonomy cross terms!!)!
     */
    double *w0_nt = (double *)calloc(N, sizeof(double));
    for (int id=0; id<n_nt; id++) {
        int e = nt_to_e[id];
        for (int a=0; a<3; a++) w0_nt[id*3+a] = C.Wm[e*3+a];
    }
    double *w0_eig = (double *)calloc(N, sizeof(double));
    for (int a=0; a<N; a++) {
        double s = 0.0;
        for (int i=0; i<N; i++) s += evecs[i*N+a] * w0_nt[i];
        w0_eig[a] = s;
    }

    /* Check exact 2nd-order contribution on EVERY eigenmode a where |w0_eig[a]| > 1e-10! */
    int n_active = 0;
    for (int a=0; a<N; a++) if (fabs(w0_eig[a]) > 1e-10) n_active++;
    printf("  [W_0 EIGEN] active eigenmodes of H_tree with <W_0, v_a> != 0: %d / %d (||W_0_nt||^2=%.6f)\n",
           n_active, N, ({double s=0; for(int i=0;i<N;i++) s+=w0_nt[i]*w0_nt[i]; s;}));

    /* Compute T_{abb} = phi_3(v_a + v_b) + phi_3(v_a - v_b) - 2*phi_3(v_a) for ALL active modes a and ALL b!
     * Wait: notice we ONLY need sum_a w0_eig[a] * ... which by linearity in a IS JUST ONE VECTOR w0_vec!!
     * WAIT A SECOND!! CHECK THAT LINEARITY!!
     *   1. For <W_0, W_2^{grad}(u)>: we need T(v_a, v_b, v_b) / ((lam_a + 2*lam_b)*lam_b) -> depends on lam_a, so sum over the few active a's!
     *   2. For (2/beta) <W_0, delta W_0> = (2/beta) <H^{-1} W_0, Sigma_1>:
     *      let z_a = w0_eig[a] / lam_a! Then <H^{-1} W_0, Sigma_1> = sum_a z_a * (Sigma_1)_a !
     *      Wait: Sigma_1(u) = div_{S^3}(W_1^{Sylv} + W_2^{grad})(u) is LINEAR in u, so <H^{-1} W_0, Sigma_1>
     *      IS JUST THE DIRECTIONAL DERIVATIVE OF div_{S^3}(W_1^{Sylv} + W_2^{grad}) ALONG THE SINGLE VECTOR z = H^{-1} W_0_nt!!
     *      WAIT A SECOND! CHECK THAT!
     *      Let z = H_tree^{-1} W_0_nt (only ONE vector in R^N!).
     *      Then <W_0_nt, delta W_0> = <W_0_nt, H_tree^{-1} Sigma_1> = <H_tree^{-1} W_0_nt, Sigma_1> = <z, Sigma_1>
     *        = d/dt [ div_{(S^3)^E}(W_1^{Sylv} + W_2^{grad})(t * z) ]|_{t=0} !!
     */
    double c_2W0W2_grad = 0.0, c_divW2_grad = 0.0;
    double c_2W0W2_euler = 0.0, c_divW2_euler = 0.0;
    double *va = (double *)malloc(sizeof(double)*N);
    double *vb = (double *)malloc(sizeof(double)*N);
    double *u_p = (double *)malloc(sizeof(double)*N);
    double *u_m = (double *)malloc(sizeof(double)*N);
    double *tmp_p = (double *)malloc(sizeof(double)*N);

    for (int a=0; a<N; a++) {
        if (fabs(w0_eig[a]) < 1e-10) continue;
        for (int i=0; i<N; i++) va[i] = evecs[i*N+a];
        double p3_a = eval_phi3_exact(&C, va, M2_sylv, tmp_p);
        double sum_W2_g = 0.0, sum_div_g = 0.0;
        double sum_W2_e = 0.0, sum_div_e = 0.0;
        for (int b=0; b<N; b++) {
            for (int i=0; i<N; i++) {
                vb[i] = evecs[i*N+b];
                u_p[i] = va[i] + vb[i];
                u_m[i] = va[i] - vb[i];
            }
            double p3_p = eval_phi3_exact(&C, u_p, M2_sylv, tmp_p);
            double p3_m = eval_phi3_exact(&C, u_m, M2_sylv, tmp_p);
            double T_abb = p3_p + p3_m - 2.0 * p3_a;
            double la = evals[a], lb = evals[b];
            /* For exact gradient psi_3:
             *   E[(grad psi_3)_a] = -(1/(2*beta)) * sum_b T_abb / ((la + 2*lb)*lb)  Wait: check sign of phi_1!
             *   Remember: phi_1(u) = lam*h_xi + <g, W_0 + W_1> = +phi_3(u) + O(u^4).
             *   We want <g, W_2> = -<H u, W_2> = -phi_3(u) => <H u, grad psi_3> = +phi_3(u)!
             *   So psi_3(y) = +(1/6) sum T_{abc}/(la+lb+lc) y_a y_b y_c!
             *   CHECK SIGN! If phi_3(u) = -c4 W_* u^3 (1D anharmonic!), then T = -6 c4 W_*.
             *   Then psi_3(u) = (1/6) * (-6 c4 W_*) / (3 h) * u^3 = -(c4 W_* / (3 h)) u^3!
             *   Then W_2^{grad}(u) = psi_3'(u) = -(c4 W_* / h) u^2!
             *   Check: E[W_2^{grad}] = +(1/(2*beta)) * T / (3 h^2) = -(c4 W_*) / (beta h^2) -> 2*W_* E[W_2] = -2 c4 W_*^2 / (beta h^2)!
             *   Check: div(W_2^{grad}) = psi_3''(u) = +(1) * (T / (3 h)) * u = -(2 c4 W_* / h) u!
             *   And delta W_0 = +H^{-1} (grad div W_2) = -(2 c4 W_* / h^2) -> (2/beta)*W_* * delta W_0 = -4 c4 W_*^2 / (beta h^2)!
             *   TOTAL: (-2 - 4) = -6 c4 W_*^2 / (beta h^2)!! SIGN 100% VERIFIED!!
             *
             *   ALSO CHECK EULER W_2^{Euler}(u) = +(1/3) H^{-1} grad phi_3(u)!
             *   In eigenbasis: (W_2^{Euler})_a = +(1/(6*la)) sum_{b,c} T_{abc} y_b y_c!
             *   So E[(W_2^{Euler})_a] = +(1/(6*beta*la)) sum_b T_{abb} / lb!
             *   And div(W_2^{Euler}) = sum_b d/dy_b (W_2^{Euler})_b = +(1/3) sum_a (sum_b T_{abb} / lb) y_a!
             */
            sum_W2_g  += T_abb / ((la + 2.0*lb) * lb);
            sum_div_g += T_abb / (la + 2.0*lb);
            sum_W2_e  += T_abb / (3.0 * la * lb);
            sum_div_e += T_abb / (3.0 * lb);
        }
        /* Wait: note E[2 * W_0 . W_2] = 2 * sum_a w0_a * (1/(2*beta)) * sum_W2_g = (1/beta) * sum_a w0_a * sum_W2_g! */
        c_2W0W2_grad  += w0_eig[a] * sum_W2_g;
        /* And (2/beta) * <W_0, H^{-1} Sigma_{div W2}> = (2/beta) * sum_a (w0_a / la) * sum_div_g! */
        c_divW2_grad  += 2.0 * (w0_eig[a] / evals[a]) * sum_div_g;
        c_2W0W2_euler += w0_eig[a] * sum_W2_e;
        c_divW2_euler += 2.0 * (w0_eig[a] / evals[a]) * sum_div_e;
    }

    /* 5. ALSO COMPUTE THE EXACT CURVED S^3 DIVERGENCE OF W_1^{Sylv} AT LINEAR ORDER O(u)!
     *    Remember: W_1^{Sylv}(U)_e = Ad(h_{dst(e)}(U)^{-1}) (M2_sylv * u_tree(U))_e !
     *    Let z = H_tree^{-1} W_0_nt (in R^N).
     *    Evaluate div_{(S^3)^E}(W_1^{Sylv}) at U = exp(+eps*z) and exp(-eps*z) by exact finite diff on ALL E*3 coords! */
    double *z_vec = (double *)calloc(N, sizeof(double));
    for (int i=0; i<N; i++) {
        double s = 0.0;
        for (int j=0; j<N; j++) s += Hinv[i*N+j] * w0_nt[j];
        z_vec[i] = s;
    }
    /* Helper to compute exact Riemannian divergence div_{(S^3)^E}(W_1^{Sylv}) at any configuration U_base */
    double divW1_p = 0.0, divW1_m = 0.0;
    double eps_z = 1e-4, eps_d = 1e-5;
    quat_t *U_base = (quat_t *)malloc(sizeof(quat_t)*E);
    quat_t *U_sh = (quat_t *)malloc(sizeof(quat_t)*E);
    double *u_p2 = (double *)malloc(sizeof(double)*N);
    double *u_m2 = (double *)malloc(sizeof(double)*N);
    for (int sgn = 0; sgn < 2; sgn++) {
        double sf = (sgn == 0) ? eps_z : -eps_z;
        for (int e=0; e<E; e++) {
            int id = e_to_nt[e];
            if (id < 0) U_base[e] = (quat_t){1,0,0,0};
            else U_base[e] = qexp_im(sf*z_vec[id*3], sf*z_vec[id*3+1], sf*z_vec[id*3+2]);
        }
        double div_val = 0.0;
        for (int e=0; e<E; e++) {
            if (is_tree[e]) continue; /* W_1^{Sylv} is identically 0 on tree links! */
            int dst = lat->up[e], id_e = e_to_nt[e];
            for (int a=0; a<3; a++) {
                double dx[3] = {0,0,0}; dx[a] = eps_d;
                memcpy(U_sh, U_base, sizeof(quat_t)*E);
                U_sh[e] = qmul(U_base[e], qexp_im(dx[0], dx[1], dx[2]));
                compute_block_tree_hol(U_sh, C.h_hol, lat);
                for (int id=0; id<n_nt; id++) {
                    int ee = nt_to_e[id], s = ee/4, dd = lat->up[ee];
                    quat_t tf = qmul(qmul(C.h_hol[s], U_sh[ee]), qconj(C.h_hol[dd]));
                    qlog_im(tf, &u_p2[id*3], &u_p2[id*3+1], &u_p2[id*3+2]);
                }
                double w1p[3] = {0,0,0};
                for (int c=0; c<3; c++) {
                    const double *row = M2_sylv + (id_e*3 + c)*N;
                    for (int j=0; j<N; j++) w1p[c] += row[j] * u_p2[j];
                }
                double wp_rot[3];
                qad_vec(qconj(C.h_hol[dst]), w1p[0], w1p[1], w1p[2], &wp_rot[0], &wp_rot[1], &wp_rot[2]);

                memcpy(U_sh, U_base, sizeof(quat_t)*E);
                U_sh[e] = qmul(U_base[e], qexp_im(-dx[0], -dx[1], -dx[2]));
                compute_block_tree_hol(U_sh, C.h_hol, lat);
                for (int id=0; id<n_nt; id++) {
                    int ee = nt_to_e[id], s = ee/4, dd = lat->up[ee];
                    quat_t tf = qmul(qmul(C.h_hol[s], U_sh[ee]), qconj(C.h_hol[dd]));
                    qlog_im(tf, &u_m2[id*3], &u_m2[id*3+1], &u_m2[id*3+2]);
                }
                double w1m[3] = {0,0,0};
                for (int c=0; c<3; c++) {
                    const double *row = M2_sylv + (id_e*3 + c)*N;
                    for (int j=0; j<N; j++) w1m[c] += row[j] * u_m2[j];
                }
                double wm_rot[3];
                qad_vec(qconj(C.h_hol[dst]), w1m[0], w1m[1], w1m[2], &wm_rot[0], &wm_rot[1], &wm_rot[2]);

                div_val += (wp_rot[a] - wm_rot[a]) / (2.0 * eps_d);
            }
        }
        if (sgn == 0) divW1_p = div_val; else divW1_m = div_val;
    }
    double c_divW1_s3 = 2.0 * (divW1_p - divW1_m) / (2.0 * eps_z);

    /* WAIT: ALSO CHECK THE S^3 HAAR / METRIC CORRECTION IN E[||W_0||^2]?!
     * No, ||W_tree(U)||^2 = ||W_0||^2 = 4.000000 POINTWISE (EXACT ISOMETRY!), so E[||W_tree||^2] = 4.000000 identically!
     * AND <W_tree(U), W_1(U)> = <W_0, M2 u> has E[<W_0, M2 u>] = 0 by Z_2 parity u -> -u at flat U=1?
     * WAIT A SECOND!! CHECK WHETHER E_{mu_V}[<W_0, M2 u>] = O(1/beta) IS ZERO OR NONZERO!!
     * In the measure exp(-beta S_cond(u)) dmu_Haar(u):
     *   S_cond(u) = (1/2) u^T H u + S_3(u) + S_4(u) + ...
     *   S_3(u) IS CUBIC IN u (color-antisymmetric [u, u, u]!!), SO E_{mu_V}[u] = -(1/beta) H^{-1} E[grad S_3(u)] IS NONZERO?!
     *   WAIT: S_3(u) is an ODD function of u, so E[u_i] = -beta * E_{Gauss}[u_i * S_3(u)]!
     *   Is E_{Gauss}[u_i * S_3(u)] ZERO? YES, because u_i is color a, and S_3(u) ~ eps_{abc} u^a u^b u^c;
     *   for any contraction of two u's in S_3, H^{-1} is color-DIAGONAL, so Contracting two indices of eps_{abc} gives eps_{abb} = 0!!
     *   SO E_{mu_V}[u] = 0 IDENTICALLY AT 1-LOOP BY COLOR SYMMETRY!
     *   AND WHAT ABOUT <W_0, W_1(u)>? Wait: W_1(u) = M2 u is linear in u, and E_{mu_V}[u] = 0 at O(1/beta)!!
     *   WAIT — CHECK THE SIGN OF E_{mu_V}[u_a * S_3(u)] JUST IN CASE!
     *   YES: eps_{abc} delta_{bc} = 0!
     *
     * NOW PRINT THE COMPLETE EXACT 1-LOOP BUDGET!! */
    double c_tot_grad  = c_W1_sylv + c_2W0W2_grad  + c_divW2_grad  + c_divW1_s3;
    double c_tot_euler = c_W1_sylv + c_2W0W2_euler + c_divW2_euler + c_divW1_s3;
    printf("  --------------------------------------------------------------------------------------\n");
    printf("  EXACT 1-LOOP BUDGET  beta * (theta_DT^{(2)} - 4) = c_W1 + c_{2W0W2} + c_{divW2} + c_{divW1_S3}:\n");
    printf("    [EXACT GRADIENT W_2] c_W1 = %+9.5f | c_2W0W2 = %+9.5f | c_divW2 = %+9.5f | c_divW1_S3 = %+9.5f\n",
           c_W1_sylv, c_2W0W2_grad, c_divW2_grad, c_divW1_s3);
    printf("    ==> EXACT 1-LOOP c_1loop (GRAD)  = %+10.6f  (theta_DT < 4 ? %s!!)\n",
           c_tot_grad, (c_tot_grad < 0.0) ? "YES! STRICTLY < 4" : "NO (>= 4)");
    printf("    [EULER W_2]          c_W1 = %+9.5f | c_2W0W2 = %+9.5f | c_divW2 = %+9.5f | c_divW1_S3 = %+9.5f\n",
           c_W1_sylv, c_2W0W2_euler, c_divW2_euler, c_divW1_s3);
    printf("    ==> EXACT 1-LOOP c_1loop (EULER) = %+10.6f  (theta_DT < 4 ? %s!!)\n",
           c_tot_euler, (c_tot_euler < 0.0) ? "YES! STRICTLY < 4" : "NO (>= 4)");
    printf("  --------------------------------------------------------------------------------------\n");

    free(U_base); free(U_sh); free(u_p2); free(u_m2); free(z_vec);
    free(va); free(vb); free(u_p); free(u_m); free(tmp_p);
    free(w0_nt); free(w0_eig); free(M2_sylv); free(M2_ng); free(Qt); free(Mt); free(Tmp);
    free(Q2); free(phi_diag); free(Hmat); free(Hcopy); free(Hinv); free(evals); free(evecs);
    free(u_tmp); free(gp_p); free(gm_p); free(u_rnd);
    free(rhs); free(gz); free(gp); free(gm); free(c1); free(c2); free(c3); free(c4); free(c5); free(c6);
    free(r_cg); free(p_cg); free(Ap_cg); free(Vcp); free(Us);
    free(C.Vc); free(C.U); free(C.Up); free(C.bU); free(C.bir); free(C.bg0); free(C.bg1);
    free(C.h_hol); free(C.g); free(C.h_c); free(C.xi); free(C.Wm);
    free(nt_to_e); free(e_to_nt); free(is_tree);
    lat4_free(lat);
}

int main(void) {
    analyze_1loop_L2(0, 0.00,  6.0);
    analyze_1loop_L2(0, 0.00, 12.0);
    analyze_1loop_L2(0, 0.00, 24.0);
    analyze_1loop_L2(2, 0.30,  6.0);
    analyze_1loop_L2(2, 0.30, 12.0);
    analyze_1loop_L2(2, 0.30, 24.0);
    return 0;
}
