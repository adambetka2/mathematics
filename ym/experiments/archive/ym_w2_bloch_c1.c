/*
 * ym_w2_bloch_c1.c — Reproducible C Library for Exact 2nd-Order Dual-Thomson & Zero-MC Bloch c_1
 * ===============================================================================================
 * Exports:
 *   1. eval_gS_and_h_batch_c0: exact color-0 Hessian & coarse-RHS matvec on arbitrary L, n_ape, alpha, lam.
 *   2. compute_c1_terms_c: exact zero-MC c_metric & c_R0^(3) (plus Gate-1 U(1) c0 split) via 8-step
 *      Neumann-preconditioned M_fp^T solve to 1e-15.
 *   3. compute_cf2_block_c: multithreaded exact zero-MC +c_f2 = E_0[||grad f_2||^2] on a 49x49 Bloch block.
 *   4. ape_batch_eval_l2_c: fast batch (S, gradS, h_xi) evaluator on L=2 for arbitrary (n_ape, alpha, lam, Vc, xi).
 *
 * Compile:
 *   clang -O3 -mcpu=apple-m1 -fno-math-errno -Wall -Wextra -shared -fPIC -pthread -I. \
 *     ym/experiments/ym_w2_bloch_c1.c -lm -o ym/experiments/libym_w2_bloch.dylib
 */
#include <math.h>
#include <stdlib.h>
#include <string.h>
#include <pthread.h>
#include "ym/experiments/ym_dual_thomson_1loop.c"

static inline void qad_conj_mat3(quat_t q, double R[9]) {
    double a = q.a, b = -q.b, c = -q.c, d = -q.d;
    R[0] = 1.0 - 2.0*(c*c + d*d); R[1] = 2.0*(b*c - a*d);       R[2] = 2.0*(b*d + a*c);
    R[3] = 2.0*(b*c + a*d);       R[4] = 1.0 - 2.0*(b*b + d*d); R[5] = 2.0*(c*d - a*b);
    R[6] = 2.0*(b*d - a*c);       R[7] = 2.0*(c*d + a*b);       R[8] = 1.0 - 2.0*(b*b + c*c);
}

static inline void L_mat3(double ux, double uy, double uz, double M[9]) {
    double t2 = ux*ux + uy*uy + uz*uz;
    double tcot, c_par;
    if (t2 < 1e-10) {
        tcot = 1.0 - t2*(1.0/3.0 + t2/45.0);
        c_par = (1.0/3.0) + t2/45.0;
    } else {
        double t = sqrt(t2);
        tcot = t / tan(t);
        c_par = (1.0 - tcot) / t2;
    }
    M[0] = tcot + c_par*ux*ux; M[1] = c_par*ux*uy - uz;     M[2] = c_par*ux*uz + uy;
    M[3] = c_par*uy*ux + uz;   M[4] = tcot + c_par*uy*uy;   M[5] = c_par*uy*uz - ux;
    M[6] = c_par*uz*ux - uy;   M[7] = c_par*uz*uy + ux;     M[8] = tcot + c_par*uz*uz;
}

static inline void mat3_mul(const double A[9], const double B[9], double C[9]) {
    for (int i=0; i<3; i++)
      for (int j=0; j<3; j++)
        C[i*3+j] = A[i*3+0]*B[0*3+j] + A[i*3+1]*B[1*3+j] + A[i*3+2]*B[2*3+j];
}

static void exact_grad_one(
    const lat4_t *lat, int N_sym, const int *sym_idx, const int *site_to_sym,
    const double *M0_inv, const double *u, const double *v_sl,
    double *g_full, quat_t *U_out,
    double *Lm_all, double *LR_all, double *rhs, double *sol, double *D0s, double *Ms
) {
    int V = lat->V, E = lat->E;
    for (int e=0; e<E; e++) {
        double ux = u[e*3], uy = u[e*3+1], uz = u[e*3+2];
        U_out[e] = qexp_im(ux, uy, uz);
        double Rm[9];
        L_mat3(ux, uy, uz, Lm_all + e*9);
        qad_conj_mat3(U_out[e], Rm);
        mat3_mul(Lm_all + e*9, Rm, LR_all + e*9);
    }
    memset(rhs, 0, sizeof(double) * (size_t)N_sym * 3);
    for (int s=0; s<V; s++) {
        int si = site_to_sym[s];
        if (si < 0) continue;
        double rx=0.0, ry=0.0, rz=0.0;
        for (int mu=0; mu<4; mu++) {
            int eo = s*4 + mu;
            const double *LR = LR_all + eo*9;
            double vx=v_sl[eo*3], vy=v_sl[eo*3+1], vz=v_sl[eo*3+2];
            rx += LR[0]*vx + LR[3]*vy + LR[6]*vz;
            ry += LR[1]*vx + LR[4]*vy + LR[7]*vz;
            rz += LR[2]*vx + LR[5]*vy + LR[8]*vz;

            int ei = lat->dn[eo]*4 + mu;
            const double *Lm = Lm_all + ei*9;
            double wx=v_sl[ei*3], wy=v_sl[ei*3+1], wz=v_sl[ei*3+2];
            rx -= Lm[0]*wx + Lm[3]*wy + Lm[6]*wz;
            ry -= Lm[1]*wx + Lm[4]*wy + Lm[7]*wz;
            rz -= Lm[2]*wx + Lm[5]*wy + Lm[8]*wz;
        }
        rhs[si*3]=rx; rhs[si*3+1]=ry; rhs[si*3+2]=rz;
    }
    for (int i=0; i<N_sym; i++) {
        double sx=0.0, sy=0.0, sz=0.0;
        const double *row = M0_inv + (size_t)i * (size_t)N_sym;
        for (int j=0; j<N_sym; j++) {
            double mij = row[j];
            sx += mij*rhs[j*3]; sy += mij*rhs[j*3+1]; sz += mij*rhs[j*3+2];
        }
        sol[i*3]=sx; sol[i*3+1]=sy; sol[i*3+2]=sz;
    }
    for (int it=0; it<8; it++) {
        for (int s=0; s<V; s++) {
            int si = site_to_sym[s];
            for (int mu=0; mu<4; mu++) {
                int e = s*4 + mu, sn = lat->up[e], sni = site_to_sym[sn];
                double dx=0.0, dy=0.0, dz=0.0;
                if (si >= 0)  { dx += sol[si*3];  dy += sol[si*3+1];  dz += sol[si*3+2]; }
                if (sni >= 0) { dx -= sol[sni*3]; dy -= sol[sni*3+1]; dz -= sol[sni*3+2]; }
                D0s[e*3]=dx; D0s[e*3+1]=dy; D0s[e*3+2]=dz;
            }
        }
        double max_r = 0.0;
        for (int i=0; i<N_sym; i++) {
            int s = sym_idx[i];
            double mx=0.0, my=0.0, mz=0.0;
            for (int mu=0; mu<4; mu++) {
                int eo = s*4 + mu;
                const double *LR = LR_all + eo*9;
                double vx=D0s[eo*3], vy=D0s[eo*3+1], vz=D0s[eo*3+2];
                mx += LR[0]*vx + LR[3]*vy + LR[6]*vz;
                my += LR[1]*vx + LR[4]*vy + LR[7]*vz;
                mz += LR[2]*vx + LR[5]*vy + LR[8]*vz;

                int ei = lat->dn[eo]*4 + mu;
                const double *Lm = Lm_all + ei*9;
                double wx=D0s[ei*3], wy=D0s[ei*3+1], wz=D0s[ei*3+2];
                mx -= Lm[0]*wx + Lm[3]*wy + Lm[6]*wz;
                my -= Lm[1]*wx + Lm[4]*wy + Lm[7]*wz;
                mz -= Lm[2]*wx + Lm[5]*wy + Lm[8]*wz;
            }
            double rx = rhs[i*3] - mx, ry = rhs[i*3+1] - my, rz = rhs[i*3+2] - mz;
            Ms[i*3]=rx; Ms[i*3+1]=ry; Ms[i*3+2]=rz;
            double m = fabs(rx); if (fabs(ry)>m) m=fabs(ry); if (fabs(rz)>m) m=fabs(rz);
            if (m > max_r) max_r = m;
        }
        if (max_r < 1e-15) break;
        for (int i=0; i<N_sym; i++) {
            double sx=0.0, sy=0.0, sz=0.0;
            const double *row = M0_inv + (size_t)i * (size_t)N_sym;
            for (int j=0; j<N_sym; j++) {
                double mij = row[j];
                sx += mij*Ms[j*3]; sy += mij*Ms[j*3+1]; sz += mij*Ms[j*3+2];
            }
            sol[i*3]+=sx; sol[i*3+1]+=sy; sol[i*3+2]+=sz;
        }
    }
    for (int s=0; s<V; s++) {
        int si = site_to_sym[s];
        for (int mu=0; mu<4; mu++) {
            int e = s*4 + mu, sn = lat->up[e], sni = site_to_sym[sn];
            double dx=0.0, dy=0.0, dz=0.0;
            if (si >= 0)  { dx += sol[si*3];  dy += sol[si*3+1];  dz += sol[si*3+2]; }
            if (sni >= 0) { dx -= sol[sni*3]; dy -= sol[sni*3+1]; dz -= sol[sni*3+2]; }
            double px = v_sl[e*3] - dx, py = v_sl[e*3+1] - dy, pz = v_sl[e*3+2] - dz;
            const double *Lm = Lm_all + e*9;
            g_full[e*3+0] = Lm[0]*px + Lm[3]*py + Lm[6]*pz;
            g_full[e*3+1] = Lm[1]*px + Lm[4]*py + Lm[7]*pz;
            g_full[e*3+2] = Lm[2]*px + Lm[5]*py + Lm[8]*pz;
        }
    }
}

static void eval_gS_and_hxi(
    const lat4_t *lat, const quat_t *U, const quat_t *Vc, int n_ape, double alpha, double lam,
    double amp_xi, double *gS, double *h_xi_out,
    quat_t *bU, double *bir, quat_t *bg0, quat_t *bg1, double *h_buf
) {
    su2_cond_grad_and_h(U, Vc, n_ape, alpha, lam, 1, gS, h_buf, lat, bU, bir, bg0, bg1);
    double hxi = 0.0;
    for (int sc=0; sc<lat->Vc; sc++) hxi += amp_xi * h_buf[(sc*4 + 0)*3 + 0];
    *h_xi_out = hxi;
}

void eval_gS_and_h_batch_c0(
    int L, int n_ape, double alpha, double lam,
    int NB, const double *u_c0_batch,
    double *gS_c0_out, double *h_xi_out
) {
    lat4_t *lat = lat4_create(L);
    int E = lat->E, E3 = E*3, Ec = lat->Ec;
    double amp_xi = 1.0 / sqrt((double)lat->Vc);
    quat_t *Vc = calloc((size_t)Ec, sizeof(quat_t)), *U = calloc((size_t)E, sizeof(quat_t));
    for (int ec=0; ec<Ec; ec++) Vc[ec] = (quat_t){1,0,0,0};
    quat_t *bU = calloc((size_t)(n_ape+1)*(size_t)E, sizeof(quat_t));
    quat_t *bg0 = calloc((size_t)E, sizeof(quat_t)), *bg1 = calloc((size_t)E, sizeof(quat_t));
    double *bir = calloc((size_t)(n_ape>0?n_ape:1)*(size_t)E, sizeof(double));
    double *gS = calloc((size_t)E3, sizeof(double)), *h_buf = calloc((size_t)Ec*3, sizeof(double));

    for (int b=0; b<NB; b++) {
        const double *ub = u_c0_batch + (size_t)b * (size_t)E;
        for (int e=0; e<E; e++) U[e] = qexp_im(ub[e], 0.0, 0.0);
        eval_gS_and_hxi(lat, U, Vc, n_ape, alpha, lam, amp_xi, gS, &h_xi_out[b], bU, bir, bg0, bg1, h_buf);
        double *go = gS_c0_out + (size_t)b * (size_t)E;
        for (int e=0; e<E; e++) go[e] = gS[e*3 + 0];
    }

    free(Vc); free(U); free(bU); free(bg0); free(bg1); free(bir); free(gS); free(h_buf);
    lat4_free(lat);
}

void compute_c1_terms_c(
    int L, int n_ape, double alpha, double lam,
    int N_sym, const int *sym_idx, const int *site_to_sym, const double *M0_inv,
    int n_modes, const double *ev_sc, const double *Q_sc,
    const double *Wstar_sc, const double *vstar_sc,
    double tv, double sv,
    double *c_metric_out, double *c_R0_3_out,
    double *c_metric_c0_out, double *c_metric_ch_out,
    double *c_R0_c0_out, double *c_R0_ch_out
) {
    lat4_t *lat = lat4_create(L);
    int E = lat->E, E3 = E*3, Ec = lat->Ec;
    double amp_xi = 1.0 / sqrt((double)lat->Vc);
    quat_t *Vc = calloc((size_t)Ec, sizeof(quat_t)), *U = calloc((size_t)E, sizeof(quat_t));
    for (int ec=0; ec<Ec; ec++) Vc[ec] = (quat_t){1,0,0,0};
    quat_t *bU = calloc((size_t)(n_ape+1)*(size_t)E, sizeof(quat_t));
    quat_t *bg0 = calloc((size_t)E, sizeof(quat_t)), *bg1 = calloc((size_t)E, sizeof(quat_t));
    double *bir = calloc((size_t)(n_ape>0?n_ape:1)*(size_t)E, sizeof(double));
    double *h_buf = calloc((size_t)Ec*3, sizeof(double));

    double *u = calloc((size_t)E3, sizeof(double)), *v_sl = calloc((size_t)E3, sizeof(double));
    double *g_full = calloc((size_t)E3, sizeof(double)), *gS = calloc((size_t)E3, sizeof(double));
    double *Lm_all = calloc((size_t)E*9, sizeof(double)), *LR_all = calloc((size_t)E*9, sizeof(double));
    double *rhs = calloc((size_t)N_sym*3, sizeof(double)), *sol = calloc((size_t)N_sym*3, sizeof(double));
    double *D0s = calloc((size_t)E3, sizeof(double)), *Ms = calloc((size_t)N_sym*3, sizeof(double));

    for (int e=0; e<E; e++) v_sl[e*3 + 0] = Wstar_sc[e];
    double w2 = 0.0; for (int e=0; e<E; e++) w2 += Wstar_sc[e]*Wstar_sc[e];

    double h1 = 1e-3, hxi = 0.0;
    for (int e=0; e<E; e++) u[e*3+0] = tv * vstar_sc[e];
    exact_grad_one(lat, N_sym, sym_idx, site_to_sym, M0_inv, u, v_sl, g_full, U, Lm_all, LR_all, rhs, sol, D0s, Ms);
    eval_gS_and_hxi(lat, U, Vc, n_ape, alpha, lam, amp_xi, gS, &hxi, bU, bir, bg0, bg1, h_buf);
    double dot = 0.0; for (int i=0; i<E3; i++) dot += gS[i]*g_full[i];
    double R0_tvp = -dot - lam * hxi;

    double cm_c0 = 0.0, cm_ch = 0.0, cr_c0 = 0.0, cr_ch = 0.0;
    for (int k=0; k<n_modes; k++) {
        const double *qk = Q_sc + (size_t)k * (size_t)E;
        double inv_ev = 1.0 / ev_sc[k];
        for (int col=0; col<2; col++) {
            double mult = (col == 0) ? 1.0 : 2.0;
            memset(u, 0, sizeof(double)*(size_t)E3);
            for (int e=0; e<E; e++) u[e*3 + col] = h1 * qk[e];
            exact_grad_one(lat, N_sym, sym_idx, site_to_sym, M0_inv, u, v_sl, g_full, U, Lm_all, LR_all, rhs, sol, D0s, Ms);
            double n2 = 0.0; for (int i=0; i<E3; i++) n2 += g_full[i]*g_full[i];
            double dm = ((n2 - w2) / (h1*h1)) * inv_ev;
            if (col == 0) cm_c0 += dm; else cm_ch += mult * dm;

            double Rp = 0.0;
            for (int sgn=-1; sgn<=1; sgn+=2) {
                memset(u, 0, sizeof(double)*(size_t)E3);
                for (int e=0; e<E; e++) {
                    u[e*3 + 0] += tv * vstar_sc[e];
                    u[e*3 + col] += (double)sgn * sv * qk[e];
                }
                exact_grad_one(lat, N_sym, sym_idx, site_to_sym, M0_inv, u, v_sl, g_full, U, Lm_all, LR_all, rhs, sol, D0s, Ms);
                eval_gS_and_hxi(lat, U, Vc, n_ape, alpha, lam, amp_xi, gS, &hxi, bU, bir, bg0, bg1, h_buf);
                double d = 0.0; for (int i=0; i<E3; i++) d += gS[i]*g_full[i];
                Rp += (-d - lam * hxi);
            }
            Rp -= 2.0 * R0_tvp;
            double dr = (Rp / (tv * sv * sv)) * inv_ev;
            if (col == 0) cr_c0 += dr; else cr_ch += mult * dr;
        }
    }
    *c_metric_c0_out = cm_c0; *c_metric_ch_out = cm_ch;
    *c_R0_c0_out = cr_c0;     *c_R0_ch_out = cr_ch;
    *c_metric_out = cm_c0 + cm_ch;
    *c_R0_3_out = cr_c0 + cr_ch;

    free(Vc); free(U); free(bU); free(bg0); free(bg1); free(bir); free(h_buf);
    free(u); free(v_sl); free(g_full); free(gS); free(Lm_all); free(LR_all);
    free(rhs); free(sol); free(D0s); free(Ms);
    lat4_free(lat);
}

typedef struct {
    int tid, nthreads, L, n_ape, N_sym, n_modes;
    double alpha, lam;
    const int *sym_idx, *site_to_sym;
    const double *M0_inv, *ev_k, *Q_k, *Wstar_sc;
    double *K12_out;
} cf2_arg_t;

static void *cf2_worker(void *p) {
    cf2_arg_t *arg = (cf2_arg_t *)p;
    int L = arg->L, n_ape = arg->n_ape, N_sym = arg->N_sym, nm = arg->n_modes;
    double alpha = arg->alpha, lam = arg->lam;
    lat4_t *lat = lat4_create(L);
    int E = lat->E, E3 = E*3, Ec = lat->Ec;
    double amp_xi = 1.0 / sqrt((double)lat->Vc);
    quat_t *Vc = calloc((size_t)Ec, sizeof(quat_t)), *U = calloc((size_t)E, sizeof(quat_t));
    for (int ec=0; ec<Ec; ec++) Vc[ec] = (quat_t){1,0,0,0};
    quat_t *bU = calloc((size_t)(n_ape+1)*(size_t)E, sizeof(quat_t));
    quat_t *bg0 = calloc((size_t)E, sizeof(quat_t)), *bg1 = calloc((size_t)E, sizeof(quat_t));
    double *bir = calloc((size_t)(n_ape>0?n_ape:1)*(size_t)E, sizeof(double));
    double *h_buf = calloc((size_t)Ec*3, sizeof(double));
    double *u = calloc((size_t)E3, sizeof(double)), *v_sl = calloc((size_t)E3, sizeof(double));
    double *g_full = calloc((size_t)E3, sizeof(double)), *gS = calloc((size_t)E3, sizeof(double));
    double *Lm_all = calloc((size_t)E*9, sizeof(double)), *LR_all = calloc((size_t)E*9, sizeof(double));
    double *rhs = calloc((size_t)N_sym*3, sizeof(double)), *sol = calloc((size_t)N_sym*3, sizeof(double));
    double *D0s = calloc((size_t)E3, sizeof(double)), *Ms = calloc((size_t)N_sym*3, sizeof(double));

    for (int e=0; e<E; e++) v_sl[e*3+0] = arg->Wstar_sc[e];
    double eps2 = 1e-3, inv2e2 = 1.0 / (2.0 * eps2 * eps2);
    int pair_idx = 0;
    for (int a=0; a<nm; a++) {
        for (int b=a+1; b<nm; b++) {
            if ((pair_idx++) % arg->nthreads != arg->tid) continue;
            const double *qa = arg->Q_k + (size_t)a * (size_t)E;
            const double *qb = arg->Q_k + (size_t)b * (size_t)E;
            double hxi = 0.0;
            memset(u, 0, sizeof(double)*(size_t)E3);
            for (int e=0; e<E; e++) { u[e*3+1] = eps2 * qa[e]; u[e*3+2] = eps2 * qb[e]; }
            exact_grad_one(lat, N_sym, arg->sym_idx, arg->site_to_sym, arg->M0_inv, u, v_sl, g_full, U, Lm_all, LR_all, rhs, sol, D0s, Ms);
            eval_gS_and_hxi(lat, U, Vc, n_ape, alpha, lam, amp_xi, gS, &hxi, bU, bir, bg0, bg1, h_buf);
            double d = 0.0; for (int i=0; i<E3; i++) d += gS[i]*g_full[i];
            double Rp = -d - lam * hxi;
            for (int e=0; e<E; e++) u[e*3+2] = -eps2 * qb[e];
            exact_grad_one(lat, N_sym, arg->sym_idx, arg->site_to_sym, arg->M0_inv, u, v_sl, g_full, U, Lm_all, LR_all, rhs, sol, D0s, Ms);
            eval_gS_and_hxi(lat, U, Vc, n_ape, alpha, lam, amp_xi, gS, &hxi, bU, bir, bg0, bg1, h_buf);
            d = 0.0; for (int i=0; i<E3; i++) d += gS[i]*g_full[i];
            double Rm = -d - lam * hxi;
            double val = (Rp - Rm) * inv2e2;
            arg->K12_out[a*nm + b] = val;
            arg->K12_out[b*nm + a] = -val;
        }
    }
    free(Vc); free(U); free(bU); free(bg0); free(bg1); free(bir); free(h_buf);
    free(u); free(v_sl); free(g_full); free(gS); free(Lm_all); free(LR_all);
    free(rhs); free(sol); free(D0s); free(Ms);
    lat4_free(lat);
    return NULL;
}

double compute_cf2_block_c(
    int L, int n_ape, double alpha, double lam,
    int N_sym, const int *sym_idx, const int *site_to_sym, const double *M0_inv,
    int n_modes, const double *ev_k, const double *Q_k, const double *Wstar_sc
) {
    double *K12 = calloc((size_t)n_modes * (size_t)n_modes, sizeof(double));
    int nthreads = 8;
    pthread_t th[8];
    cf2_arg_t args[8];
    for (int t=0; t<nthreads; t++) {
        args[t] = (cf2_arg_t){t, nthreads, L, n_ape, N_sym, n_modes, alpha, lam,
                              sym_idx, site_to_sym, M0_inv, ev_k, Q_k, Wstar_sc, K12};
        pthread_create(&th[t], NULL, cf2_worker, &args[t]);
    }
    for (int t=0; t<nthreads; t++) pthread_join(th[t], NULL);
    double cf2 = 0.0;
    for (int a=0; a<n_modes; a++)
      for (int b=0; b<n_modes; b++) {
          double kab = K12[a*n_modes + b];
          double mab = -kab / (ev_k[a] + ev_k[b]);
          cf2 += mab * mab * (1.0/ev_k[a] + 1.0/ev_k[b]);
      }
    free(K12);
    return cf2;
}

/* Batch (S, gradS, h_xi) evaluator on L=2 for direct finite-beta zero-truncation DT(2) & flat torons */
static lat4_t *g_l2 = NULL;
void ape_batch_eval_l2_c(
    const double *U_batch, const double *Vc_in, const double *xi_in,
    int NB, int n_ape, double alpha, double lam,
    double *S_out, double *gS_out, double *h_xi_out
) {
    if (!g_l2) g_l2 = lat4_create(2);
    const lat4_t *lat = g_l2;
    int E = lat->E, E3 = E*3, Ec = lat->Ec;
    quat_t *Vc = calloc((size_t)Ec, sizeof(quat_t));
    for (int ec=0; ec<Ec; ec++)
        Vc[ec] = (quat_t){Vc_in[ec*4], Vc_in[ec*4+1], Vc_in[ec*4+2], Vc_in[ec*4+3]};
    quat_t *U = calloc((size_t)E, sizeof(quat_t));
    quat_t *bU = calloc((size_t)(n_ape+1)*(size_t)E, sizeof(quat_t));
    quat_t *bg0 = calloc((size_t)E, sizeof(quat_t)), *bg1 = calloc((size_t)E, sizeof(quat_t));
    double *bir = calloc((size_t)(n_ape>0?n_ape:1)*(size_t)E, sizeof(double));
    double *h_buf = calloc((size_t)Ec*3, sizeof(double));

    for (int b=0; b<NB; b++) {
        const double *ub = U_batch + (size_t)b * (size_t)E * 4;
        for (int e=0; e<E; e++) U[e] = (quat_t){ub[e*4], ub[e*4+1], ub[e*4+2], ub[e*4+3]};
        double *go = gS_out + (size_t)b * (size_t)E3;
        su2_cond_grad_and_h(U, Vc, n_ape, alpha, lam, 1, go, h_buf, lat, bU, bir, bg0, bg1);
        double S = 0.0;
        for (int p=0; p<lat->V*6; p++) {
            const int *pe = lat->plq_e + p*4;
            quat_t W = qmul(qmul(U[pe[0]], U[pe[1]]), qmul(qconj(U[pe[2]]), qconj(U[pe[3]])));
            S += W.a;
        }
        const quat_t *Bfin = bU + (size_t)n_ape * (size_t)E;
        for (int ec=0; ec<Ec; ec++) {
            quat_t Bc = qmul(Bfin[lat->blk_e1[ec]], Bfin[lat->blk_e2[ec]]);
            S += lam * qdot(Vc[ec], Bc);
        }
        S_out[b] = S;
        double hxi = 0.0;
        for (int i=0; i<Ec*3; i++) hxi += xi_in[i] * h_buf[i];
        h_xi_out[b] = hxi;
    }
    free(Vc); free(U); free(bU); free(bg0); free(bg1); free(bir); free(h_buf);
}
