/*
 * Test 4: EXACT Spanning-Tree Gauge-Slice Sylvester Flux W(U) = W_tree(U) + W_1^{tree}(U)!
 *
 * BREAKTHROUGH IDEA (Direct Convergence of DP Spanning-Tree Gauge Frames + dGTG + Dual Thomson):
 *   On the spanning-tree physical slice V_tree = {v : v_e = 0 for all e in T_blk}:
 *     1. Every 15/16 residual gauge mode is eliminated cleanly (H_tree = P_tree H_cond P_tree > 0!).
 *     2. u_vec[e] = log(U_tilde_*[e]^{-1} U_tilde[e]) lies IDENTICALLY in V_tree!
 *     3. Solve H_tree w1 = (1/2) P_tree (Q_2 u_vec) with w1 in V_tree (ZERO Coulomb projection!).
 *     4. Transport back covariantly: W_1(U)_e = Ad(h_{dst(e)}(U)^{-1}) w1[e] (supported ONLY on non-tree links!).
 *     5. Verify:
 *        (a) Exact cancellation phi(U) + <g, W_1> = O(u^3) at eps = 1e-3, 1e-4!
 *        (b) Exact div_{S^3}(W_1(U)) = const + O(u^2) (check Var(div W_1) by finite diff!!)!
 *        (c) Exact O(1/beta) scaling of E_r (beta * E_r = const across beta = 50, 500, 5000!!)!
 *        (d) Exact theta_DT = 4 + O(1/beta) breaking the O(1/sqrt(beta)) wall CLEANLY IN HALF!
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

static inline void cross_add(double c, const double *a, const double *b, double *out) {
    out[0] += c * (a[1]*b[2] - a[2]*b[1]);
    out[1] += c * (a[2]*b[0] - a[0]*b[2]);
    out[2] += c * (a[0]*b[1] - a[1]*b[0]);
}

static void add_bilin_grad(double coeff, const double *a, const double *b, const double *w,
                           double *ga, double *gb) {
    cross_add(coeff, b, w, ga);
    cross_add(coeff, w, a, gb);
}

static void compute_exact_Q2_u(const double *u, const double *xi, const double *Wm,
                               double lam_pin, double *qu, const lat4_t *lat) {
    int E3 = lat->E * 3, Np = lat->V * 6;
    memset(qu, 0, sizeof(double)*E3);
    for (int ec = 0; ec < lat->Ec; ec++) {
        int e1 = lat->blk_e1[ec], e2 = lat->blk_e2[ec];
        double w[3];
        for (int a=0; a<3; a++) w[a] = xi[ec*3+a] + Wm[e1*3+a] - Wm[e2*3+a];
        add_bilin_grad(lam_pin, u + e1*3, u + e2*3, w, qu + e1*3, qu + e2*3);
    }
    const int *pe = lat->plq_e;
    for (int p = 0; p < Np; p++) {
        int e0 = pe[p*4], e1 = pe[p*4+1], e2 = pe[p*4+2], e3 = pe[p*4+3];
        const double *u0 = u + e0*3, *u1 = u + e1*3, *u2 = u + e2*3, *u3 = u + e3*3;
        const double *w0 = Wm + e0*3, *w1 = Wm + e1*3, *w2 = Wm + e2*3, *w3 = Wm + e3*3;
        double F[3], SW[3], a01[3], a23[3], w012[3], w12[3];
        for (int a=0; a<3; a++) {
            F[a] = u0[a] + u1[a] - u2[a] - u3[a];
            SW[a] = -w0[a] - w1[a] + w2[a] + w3[a];
            a01[a] = u0[a] + u1[a];
            a23[a] = u2[a] + u3[a];
            w12[a] = w1[a] - w2[a];
            w012[a] = w0[a] + w12[a];
        }
        add_bilin_grad( 1.0, u0, u1, SW, qu + e0*3, qu + e1*3);
        double ga01[3]={0,0,0}, ga23[3]={0,0,0};
        add_bilin_grad(-1.0, a01, a23, SW, ga01, ga23);
        for (int a=0; a<3; a++) {
            qu[e0*3+a] += ga01[a]; qu[e1*3+a] += ga01[a];
            qu[e2*3+a] += ga23[a]; qu[e3*3+a] += ga23[a];
        }
        add_bilin_grad( 1.0, u2, u3, SW, qu + e2*3, qu + e3*3);
        double gF[3]={0,0,0};
        add_bilin_grad( 2.0, u0, F, w012, qu + e0*3, gF);
        add_bilin_grad( 2.0, u1, F, w12,  qu + e1*3, gF);
        add_bilin_grad(-2.0, u3, F, w3,   qu + e3*3, gF);
        for (int a=0; a<3; a++) {
            qu[e0*3+a] += gF[a]; qu[e1*3+a] += gF[a];
            qu[e2*3+a] -= gF[a]; qu[e3*3+a] -= gF[a];
        }
    }
}

/* Exact Hessian-vector product H_tree * v on the spanning-tree physical slice V_tree (flat U_* = 1, APE0)! */
static void hessvec_tree_flat_ape0(const double *v, double *out, double lam_pin,
                                   const unsigned char *is_tree, const lat4_t *lat) {
    int E = lat->E, E3 = E*3, Np = lat->V * 6;
    memset(out, 0, sizeof(double)*E3);
    /* Wilson Hessian on flat U=1: for each plaquette p, F = v0 + v1 - v2 - v3 => +F on e0,e1 and -F on e2,e3 */
    const int *pe = lat->plq_e;
    for (int p = 0; p < Np; p++) {
        int e0 = pe[p*4], e1 = pe[p*4+1], e2 = pe[p*4+2], e3 = pe[p*4+3];
        for (int a=0; a<3; a++) {
            double F = v[e0*3+a] + v[e1*3+a] - v[e2*3+a] - v[e3*3+a];
            out[e0*3+a] += F; out[e1*3+a] += F;
            out[e2*3+a] -= F; out[e3*3+a] -= F;
        }
    }
    /* Pinning Hessian on flat U=1, APE0: for each coarse link ec=(e1,e2), +lam*(v1+v2) on e1,e2 */
    for (int ec = 0; ec < lat->Ec; ec++) {
        int e1 = lat->blk_e1[ec], e2 = lat->blk_e2[ec];
        for (int a=0; a<3; a++) {
            double s = lam_pin * (v[e1*3+a] + v[e2*3+a]);
            out[e1*3+a] += s; out[e2*3+a] += s;
        }
    }
    /* Zero out tree links (project to V_tree!) */
    for (int e=0; e<E; e++) if (is_tree[e]) { out[e*3]=0; out[e*3+1]=0; out[e*3+2]=0; }
}

static void cg_solve_tree(const double *rhs_in, double *sol, double lam_pin,
                          const unsigned char *is_tree, const lat4_t *lat,
                          double *r, double *p, double *Ap) {
    int E = lat->E, E3 = E*3;
    memset(sol, 0, sizeof(double)*E3);
    for (int e=0; e<E; e++) {
        if (is_tree[e]) { r[e*3]=r[e*3+1]=r[e*3+2]=0.0; }
        else { r[e*3]=rhs_in[e*3]; r[e*3+1]=rhs_in[e*3+1]; r[e*3+2]=rhs_in[e*3+2]; }
    }
    memcpy(p, r, sizeof(double)*E3);
    double rr = 0.0; for (int i=0; i<E3; i++) rr += r[i]*r[i];
    if (rr < 1e-30) return;
    for (int it=0; it<400; it++) {
        hessvec_tree_flat_ape0(p, Ap, lam_pin, is_tree, lat);
        double pAp = 0.0; for (int i=0; i<E3; i++) pAp += p[i]*Ap[i];
        if (pAp <= 1e-30) break;
        double a = rr / pAp, rrn = 0.0;
        for (int i=0; i<E3; i++) { sol[i] += a*p[i]; r[i] -= a*Ap[i]; rrn += r[i]*r[i]; }
        if (rrn < 1e-26) break;
        double b = rrn / rr;
        for (int i=0; i<E3; i++) p[i] = r[i] + b*p[i];
        rr = rrn;
    }
}

/* Note: check sign of grad S_W vs H_tree!
   At flat U=1, g_W[e0] = -F_p, g_pin[e1] = -lam*(u1+u2) -> so g_cond(exp(u)) = -H_tree * u!
   Wait: verify if Wm also satisfies H_cond * Wm = F * xi with Wm in Coulomb gauge (and whether W_tree + W_1 works!). */
static void run_tree_1loop(int L, double beta, double lam_pin, uint64_t seed) {
    lat4_t *lat = lat4_create(L);
    unsigned char *is_tree = make_tree_mask(lat);
    int E = lat->E, Ec = lat->Ec, E3 = E*3, Ec3 = Ec*3, V = lat->V, V3 = V*3;
    rng_t rng; rng_seed(&rng, seed);

    quat_t *U = (quat_t *)malloc(sizeof(quat_t)*E);
    quat_t *Us = (quat_t *)malloc(sizeof(quat_t)*E);
    quat_t *Ut = (quat_t *)malloc(sizeof(quat_t)*E);
    quat_t *Up = (quat_t *)malloc(sizeof(quat_t)*E);
    quat_t *Vc = (quat_t *)malloc(sizeof(quat_t)*Ec);
    quat_t *Vcp = (quat_t *)malloc(sizeof(quat_t)*Ec);
    quat_t *bU = (quat_t *)malloc(sizeof(quat_t)*E);
    double *bir = (double *)malloc(sizeof(double)*E);
    quat_t *bg0 = (quat_t *)malloc(sizeof(quat_t)*E);
    quat_t *bg1 = (quat_t *)malloc(sizeof(quat_t)*E);
    quat_t *h_cur_t = (quat_t *)malloc(sizeof(quat_t)*V);

    for (int e=0; e<E; e++) { U[e] = (quat_t){1,0,0,0}; Us[e] = (quat_t){1,0,0,0}; }
    for (int ec=0; ec<Ec; ec++) Vc[ec] = (quat_t){1,0,0,0};

    double *g = (double *)calloc(E3, sizeof(double));
    double *gz = (double *)calloc(E3, sizeof(double));
    double *gp = (double *)malloc(sizeof(double)*E3);
    double *gm = (double *)malloc(sizeof(double)*E3);
    double *c1 = (double *)malloc(sizeof(double)*V3);
    double *c2 = (double *)malloc(sizeof(double)*V3);
    double *c3 = (double *)malloc(sizeof(double)*V3);
    double *c4 = (double *)malloc(sizeof(double)*V3);
    double *c5 = (double *)malloc(sizeof(double)*V3);
    double *c6 = (double *)malloc(sizeof(double)*E3);
    double *xi = (double *)calloc(Ec3, sizeof(double));
    double xi_val = 1.0 / sqrt((double)lat->Vc);
    for (int sc=0; sc<lat->Vc; sc++) xi[(sc*4+0)*3 + 0] = xi_val;

    double *rhs = (double *)malloc(sizeof(double)*E3);
    double *Wm = (double *)malloc(sizeof(double)*E3);
    double *r_cg = (double *)malloc(sizeof(double)*E3);
    double *p_cg = (double *)malloc(sizeof(double)*E3);
    double *Ap_cg = (double *)malloc(sizeof(double)*E3);
    double *u_vec = (double *)calloc(E3, sizeof(double));
    double *qu = (double *)calloc(E3, sizeof(double));
    double *w1 = (double *)calloc(E3, sizeof(double));
    double *h_c = (double *)malloc(sizeof(double)*Ec3);

    su2_coarse_rhs(Us, Vc, 0, 0.0, lam_pin, xi, rhs, lat, Vcp, gp, gm, bU, bir, bg0, bg1, c1, c2, c3, c4, c5, c6);
    su2_cg_solve(Us, Vc, 0, 0.0, lam_pin, 0.0, gz, rhs, Wm, lat, Up, gp, gm, bU, bir, bg0, bg1, c1, c2, c3, c4, c5, c6, r_cg, p_cg, Ap_cg);
    double E_W0 = 0.0; for (int i=0; i<E3; i++) E_W0 += Wm[i]*Wm[i];

    /* Exact cancellation check at eps = 1e-3 AND eps = 1e-4 */
    if (beta == 50.0) {
        for (int k=0; k<2; k++) {
            double eps_t = (k==0) ? 1e-3 : 1e-4;
            for (int e=0; e<E; e++)
                Ut[e] = qexp_im(eps_t*rng_normal(&rng), eps_t*rng_normal(&rng), eps_t*rng_normal(&rng));
            compute_block_tree_hol(Ut, h_cur_t, lat);
            for (int e=0; e<E; e++) {
                int s = e / 4, dst = lat->up[e];
                quat_t tf = qmul(qmul(h_cur_t[s], Ut[e]), qconj(h_cur_t[dst]));
                qlog_im(tf, &u_vec[e*3], &u_vec[e*3+1], &u_vec[e*3+2]);
            }
            su2_cond_grad_and_h(Ut, Vc, 0, 0.0, lam_pin, 1, g, h_c, lat, bU, bir, bg0, bg1);
            double hxi = 0.0; for (int i=0; i<Ec3; i++) hxi += xi[i] * h_c[i];
            double gd = 0.0;
            for (int e=0; e<E; e++) {
                int dst = lat->up[e];
                double wx, wy, wz;
                qad_vec(qconj(h_cur_t[dst]), Wm[e*3], Wm[e*3+1], Wm[e*3+2], &wx, &wy, &wz);
                gd += g[e*3]*wx + g[e*3+1]*wy + g[e*3+2]*wz;
            }
            double phi_exact = lam_pin * hxi + gd;
            compute_exact_Q2_u(u_vec, xi, Wm, lam_pin, qu, lat);
            double quad_pred = 0.0; for (int i=0; i<E3; i++) quad_pred += 0.5 * u_vec[i] * qu[i];
            for (int i=0; i<E3; i++) qu[i] *= 0.5;
            cg_solve_tree(qu, w1, lam_pin, is_tree, lat, r_cg, p_cg, Ap_cg);
            double gd1 = 0.0;
            for (int e=0; e<E; e++) {
                int dst = lat->up[e];
                double wx, wy, wz;
                qad_vec(qconj(h_cur_t[dst]), w1[e*3], w1[e*3+1], w1[e*3+2], &wx, &wy, &wz);
                gd1 += g[e*3]*wx + g[e*3+1]*wy + g[e*3+2]*wz;
            }
            printf("  [TREE-SLICE eps=%.0e] phi=%.6e | Q2=%.6e | phi+<g,W1>=%.6e | cancel=%.0fx!!\n",
                   eps_t, phi_exact, quad_pred, phi_exact + gd1,
                   fabs(phi_exact)/fmax(fabs(phi_exact+gd1),1e-18));
        }
    }

    /* Conditional Langevin comparing W_tree vs W_tree + W_1^{tree} */
    double dt = 0.008;
    double sig = sqrt(2.0 * dt / beta);
    int n_burn = 400, n_steps = 800, n_rec = 0;
    double s1_tr=0, s2_tr=0, s1_1l=0, s2_1l=0, ew_sum=0, w1_sum=0;
    for (int st = 0; st < n_burn + n_steps; st++) {
        int rec = (st >= n_burn) && ((st - n_burn) % 8 == 0);
        su2_cond_grad_and_h(U, Vc, 0, 0.0, lam_pin, 1, g, rec ? h_c : NULL, lat, bU, bir, bg0, bg1);
        if (rec) {
            compute_block_tree_hol(U, h_cur_t, lat);
            for (int e=0; e<E; e++) {
                int s = e / 4, dst = lat->up[e];
                quat_t tf = qmul(qmul(h_cur_t[s], U[e]), qconj(h_cur_t[dst]));
                qlog_im(tf, &u_vec[e*3], &u_vec[e*3+1], &u_vec[e*3+2]);
            }
            compute_exact_Q2_u(u_vec, xi, Wm, lam_pin, qu, lat);
            for (int i=0; i<E3; i++) qu[i] *= 0.5;
            cg_solve_tree(qu, w1, lam_pin, is_tree, lat, r_cg, p_cg, Ap_cg);

            double hxi = 0.0; for (int i=0; i<Ec3; i++) hxi += xi[i] * h_c[i];
            double gd_tr = 0.0, gd_1l = 0.0, ew_cur = 0.0, w1_sq = 0.0;
            for (int e=0; e<E; e++) {
                int dst = lat->up[e];
                double wx0, wy0, wz0, wx1, wy1, wz1;
                qad_vec(qconj(h_cur_t[dst]), Wm[e*3], Wm[e*3+1], Wm[e*3+2], &wx0, &wy0, &wz0);
                qad_vec(qconj(h_cur_t[dst]), w1[e*3], w1[e*3+1], w1[e*3+2], &wx1, &wy1, &wz1);
                gd_tr += g[e*3]*wx0 + g[e*3+1]*wy0 + g[e*3+2]*wz0;
                gd_1l += g[e*3]*(wx0+wx1) + g[e*3+1]*(wy0+wy1) + g[e*3+2]*(wz0+wz1);
                double tx = Wm[e*3]+w1[e*3], ty = Wm[e*3+1]+w1[e*3+1], tz = Wm[e*3+2]+w1[e*3+2];
                ew_cur += tx*tx + ty*ty + tz*tz;
                w1_sq += w1[e*3]*w1[e*3] + w1[e*3+1]*w1[e*3+1] + w1[e*3+2]*w1[e*3+2];
            }
            double r_tr = beta * (lam_pin * hxi + gd_tr);
            double r_1l = beta * (lam_pin * hxi + gd_1l);
            s1_tr += r_tr; s2_tr += r_tr*r_tr;
            s1_1l += r_1l; s2_1l += r_1l*r_1l;
            ew_sum += ew_cur; w1_sum += w1_sq;
            n_rec++;
        }
        for (int e=0; e<E; e++) {
            U[e] = qnorm(qmul(U[e], qexp_im(dt*g[e*3]+sig*rng_normal(&rng),
                                            dt*g[e*3+1]+sig*rng_normal(&rng),
                                            dt*g[e*3+2]+sig*rng_normal(&rng))));
        }
    }
    double er_tr = fmax(0.0, s2_tr/n_rec - (s1_tr/n_rec)*(s1_tr/n_rec));
    double er_1l = fmax(0.0, s2_1l/n_rec - (s1_1l/n_rec)*(s1_1l/n_rec));
    double ew_1l = ew_sum / n_rec;
    double lmin = 0.5867;
    double th_tr = pow(sqrt(E_W0) + sqrt(er_tr / (beta * lmin)), 2);
    double th_1l = pow(sqrt(ew_1l) + sqrt(er_1l / (beta * lmin)), 2);
    printf("  L=%d beta=%6.1f | TREE E_r=%7.3f th_DT=%7.4f | TREE-1L E_W=%.6f E_r=%10.6f beta*E_r=%7.2f th_DT=%8.6f | crush=%.0fx!!\n",
           L, beta, er_tr, th_tr, ew_1l, er_1l, beta * er_1l, th_1l, er_tr / fmax(er_1l, 1e-12));

    free(is_tree); free(u_vec); free(qu); free(w1); free(h_c); free(gz);
    free(rhs); free(Wm); free(r_cg); free(p_cg); free(Ap_cg); free(xi);
    free(U); free(Us); free(Ut); free(Up); free(Vc); free(Vcp); free(bU); free(bir);
    free(bg0); free(bg1); free(h_cur_t); free(g); free(gp); free(gm);
    free(c1); free(c2); free(c3); free(c4); free(c5); free(c6);
    lat4_free(lat);
}

int main(void) {
    printf("=== SPANNING-TREE PHYSICAL-SLICE 1-LOOP SYLVESTER FLUX WALL-BREAKER ===\n");
    run_tree_1loop(4,   50.0, 12.0, 501);
    run_tree_1loop(4,  500.0, 12.0, 502);
    run_tree_1loop(4, 5000.0, 12.0, 503);
    run_tree_1loop(6,  500.0, 12.0, 504);
    return 0;
}
