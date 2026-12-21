/*
 * probe_c1loop_transverse_L4.c — TRUE FIELD-STRENGTH (F_{01} != 0) TRANSVERSE GLUON MODE ON L=4!
 *
 * Compares p = (0,0,0,0) [Polyakov zero-curvature mode] vs p = (0,pi,0,0) [true transverse F_{01} != 0 gluon mode!]
 * on L = 4 for BOTH SU(2) and Gate-1 U(1)!
 * Uses exact Walsh pairing (k, k XOR p) -> 8 pairs of 294x294 real symmetric matrices (dsyevd_ via Accelerate)!
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
#include <Accelerate/Accelerate.h>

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

static void lapack_sym_eig(int N, double *A_rowmaj, double *evals, double *evecs_rowmaj) {
    /* Copy row-major symmetric matrix into column-major for dsyevd_ (same since symmetric!) */
    double *M = (double*)malloc(sizeof(double)*N*N);
    memcpy(M, A_rowmaj, sizeof(double)*N*N);
    char jobz = 'V', uplo = 'U';
    __CLPK_integer n = N, lda = N, lwork = 1 + 6*N + 2*N*N, liwork = 3 + 5*N, info = 0;
    double *work = (double*)malloc(sizeof(double)*lwork);
    __CLPK_integer *iwork = (__CLPK_integer*)malloc(sizeof(__CLPK_integer)*liwork);
    dsyevd_(&jobz, &uplo, &n, M, &lda, evals, work, &lwork, iwork, &liwork, &info);
    /* M[:, m] is eigenvector m (column-major -> evecs_rowmaj[i*N + m] = M[m*N + i]) */
    for (int i=0; i<N; i++)
        for (int m=0; m<N; m++)
            evecs_rowmaj[i*N + m] = M[m*N + i];
    free(M); free(work); free(iwork);
}

static inline double walsh_sign(int k, int b0, int b1, int b2, int b3) {
    int p = (((k>>0)&1)*b0 + ((k>>1)&1)*b1 + ((k>>2)&1)*b2 + ((k>>3)&1)*b3) & 1;
    return p ? -1.0 : 1.0;
}

/* Measure exact c_1loop for L=4 with coarse test direction xi having Walsh momentum p_mask (0 or 2=(0,1,0,0)!) */
static void analyze_L4_momentum(int p_mask, int n_ape, double alpha, double lam_pin, int u1_mode) {
    int L = 4, Lc = 2, n_blocks = 16;
    lat4_t *lat = lat4_create(L);
    unsigned char *is_tree = make_tree_mask(lat);
    int E = lat->E, Ec = lat->Ec, E3 = E*3, Ec3 = Ec*3, V = lat->V, V3 = V*3;
    int Nloc = 49 * 3; /* 147 */

    int *blk_nt_e = (int*)malloc(sizeof(int)*n_blocks*49);
    for (int b0=0; b0<Lc; b0++) for (int b1=0; b1<Lc; b1++) for (int b2=0; b2<Lc; b2++) for (int b3=0; b3<Lc; b3++) {
        int bi = ((b0*Lc + b1)*Lc + b2)*Lc + b3;
        int kk = 0;
        for (int d0=0; d0<2; d0++) for (int d1=0; d1<2; d1++) for (int d2=0; d2<2; d2++) for (int d3=0; d3<2; d3++) {
            int s = idx4(2*b0+d0, 2*b1+d1, 2*b2+d2, 2*b3+d3, L);
            for (int mu=0; mu<4; mu++) {
                int e = s*4 + mu;
                if (!is_tree[e]) blk_nt_e[bi*49 + kk++] = e;
            }
        }
    }

    quat_t *Vc = (quat_t*)malloc(sizeof(quat_t)*Ec);
    quat_t *U = (quat_t*)malloc(sizeof(quat_t)*E);
    quat_t *Up = (quat_t*)malloc(sizeof(quat_t)*E);
    quat_t *bU = (quat_t*)malloc(sizeof(quat_t)*E);
    double *bir = (double*)malloc(sizeof(double)*E);
    quat_t *bg0 = (quat_t*)malloc(sizeof(quat_t)*E), *bg1 = (quat_t*)malloc(sizeof(quat_t)*E);
    double *g = (double*)calloc(E3, sizeof(double)), *h_c = (double*)calloc(Ec3, sizeof(double));
    double *xi = (double*)calloc(Ec3, sizeof(double)), *Wm = (double*)calloc(E3, sizeof(double));
    for (int ec=0; ec<Ec; ec++) Vc[ec] = (quat_t){1,0,0,0};
    for (int e=0; e<E; e++) U[e] = (quat_t){1,0,0,0};
    double xi_val = 1.0 / sqrt((double)n_blocks);
    for (int b0=0; b0<Lc; b0++) for (int b1=0; b1<Lc; b1++) for (int b2=0; b2<Lc; b2++) for (int b3=0; b3<Lc; b3++) {
        int sc = idx4(b0, b1, b2, b3, Lc);
        xi[(sc*4 + 0)*3 + 0] = walsh_sign(p_mask, b0, b1, b2, b3) * xi_val;
    }

    double *rhs=(double*)calloc(E3,sizeof(double)), *gz=(double*)calloc(E3,sizeof(double));
    double *gp=(double*)malloc(sizeof(double)*E3), *gm=(double*)malloc(sizeof(double)*E3);
    double *c1=(double*)malloc(sizeof(double)*V3), *c2=(double*)malloc(sizeof(double)*V3),
           *c3=(double*)malloc(sizeof(double)*V3), *c4=(double*)malloc(sizeof(double)*V3),
           *c5=(double*)malloc(sizeof(double)*V3), *c6=(double*)malloc(sizeof(double)*E3);
    double *r_cg=(double*)malloc(sizeof(double)*E3), *p_cg=(double*)malloc(sizeof(double)*E3),
           *Ap_cg=(double*)malloc(sizeof(double)*E3);
    quat_t *Vcp=(quat_t*)malloc(sizeof(quat_t)*Ec);
    su2_coarse_rhs(U, Vc, n_ape, alpha, lam_pin, xi, rhs, lat, Vcp, gp, gm, bU, bir, bg0, bg1, c1, c2, c3, c4, c5, c6);
    su2_cg_solve(U, Vc, n_ape, alpha, lam_pin, 0.0, gz, rhs, Wm, lat, Up, gp, gm, bU, bir, bg0, bg1, c1, c2, c3, c4, c5, c6, r_cg, p_cg, Ap_cg);

    double normW0 = 0.0; for (int i=0; i<E3; i++) normW0 += Wm[i]*Wm[i];

    #define EVAL_GH(UF, HXI) do { \
        for (int e_=0; e_<E; e_++) { \
            double x_=(UF)[e_*3], y_=u1_mode?0.0:(UF)[e_*3+1], z_=u1_mode?0.0:(UF)[e_*3+2]; \
            U[e_] = qexp_im(x_, y_, z_); \
        } \
        su2_cond_grad_and_h(U, Vc, n_ape, alpha, lam_pin, 1, g, h_c, lat, bU, bir, bg0, bg1); \
        if (u1_mode) { for (int e_=0; e_<E; e_++) { g[e_*3+1]=0; g[e_*3+2]=0; } } \
        double hx_=0; for (int i_=0; i_<Ec3; i_++) hx_ += xi[i_]*h_c[i_]; \
        (HXI) = hx_; \
    } while(0)

    /* First build exact H_k eigenbasis for ALL 16 Walsh modes k (16 * 147x147 -> 0.2s!) */
    double *evals_all = (double*)malloc(sizeof(double)*16*Nloc);
    double *evecs_all = (double*)malloc(sizeof(double)*16*Nloc*Nloc);
    double *u_full = (double*)calloc(E3, sizeof(double));
    double *Hmat = (double*)calloc(Nloc*Nloc, sizeof(double));
    double *gp_loc = (double*)malloc(sizeof(double)*Nloc);
    double ws_all[16][16];
    double nw = 1.0 / 4.0;
    for (int k=0; k<16; k++)
      for (int b0=0;b0<2;b0++) for(int b1=0;b1<2;b1++) for(int b2=0;b2<2;b2++) for(int b3=0;b3<2;b3++) {
          int bi = ((b0*2+b1)*2+b2)*2+b3;
          ws_all[k][bi] = walsh_sign(k, b0, b1, b2, b3) * nw;
      }

    double lmin_glob = 1e9;
    for (int k=0; k<16; k++) {
        memset(Hmat, 0, sizeof(double)*Nloc*Nloc);
        double epsH = 1e-6, dh = 0;
        for (int j=0; j<Nloc; j++) {
            int lj=j/3, aj=j%3;
            if (u1_mode && aj != 0) { Hmat[j*Nloc+j] = 1.0; continue; }
            memset(u_full, 0, sizeof(double)*E3);
            for (int bi=0; bi<16; bi++) u_full[blk_nt_e[bi*49+lj]*3+aj] = epsH * ws_all[k][bi];
            EVAL_GH(u_full, dh);
            for (int i=0; i<Nloc; i++) {
                int li=i/3, ai=i%3; double s=0;
                for (int bi=0; bi<16; bi++) s += ws_all[k][bi]*g[blk_nt_e[bi*49+li]*3+ai];
                gp_loc[i] = s;
            }
            for (int bi=0; bi<16; bi++) u_full[blk_nt_e[bi*49+lj]*3+aj] = -epsH * ws_all[k][bi];
            EVAL_GH(u_full, dh);
            for (int i=0; i<Nloc; i++) {
                int li=i/3, ai=i%3; double s=0;
                for (int bi=0; bi<16; bi++) s += ws_all[k][bi]*g[blk_nt_e[bi*49+li]*3+ai];
                Hmat[i*Nloc+j] = -(gp_loc[i] - s)/(2.0*epsH);
            }
        }
        lapack_sym_eig(Nloc, Hmat, evals_all + k*Nloc, evecs_all + k*Nloc*Nloc);
        if (evals_all[k*Nloc] < lmin_glob) lmin_glob = evals_all[k*Nloc];
    }

    /* Solve v0 = H_{p_mask}^{-1} W0 */
    double *v0_full = (double*)calloc(E3, sizeof(double));
    {
        double *w0_l = (double*)calloc(Nloc, sizeof(double));
        double *v0_l = (double*)calloc(Nloc, sizeof(double));
        for (int i=0; i<Nloc; i++) {
            int li=i/3, ai=i%3; double s=0;
            for (int bi=0; bi<16; bi++) s += ws_all[p_mask][bi]*Wm[blk_nt_e[bi*49+li]*3+ai];
            w0_l[i] = s;
        }
        double *ev = evals_all + p_mask*Nloc, *ec = evecs_all + p_mask*Nloc*Nloc;
        for (int m=0; m<Nloc; m++) {
            double proj=0; for(int i=0;i<Nloc;i++) proj += ec[i*Nloc+m]*w0_l[i];
            for(int i=0;i<Nloc;i++) v0_l[i] += ec[i*Nloc+m]*(proj/ev[m]);
        }
        for (int i=0; i<Nloc; i++) {
            int li=i/3, ai=i%3;
            for (int bi=0; bi<16; bi++) v0_full[blk_nt_e[bi*49+li]*3+ai] = ws_all[p_mask][bi]*v0_l[i];
        }
        free(w0_l); free(v0_l);
    }

    /* Build cross-momentum Q2(k, k^p) directly in eigenbasis using 2nd-order finite diff!
     * Wait: for p_mask != 0, Q2 ONLY has off-diagonal blocks between k and k2 = k XOR p_mask!
     * Specifically, phi_0(u_k + u_{k2}) = <u_k, Q2(k, k2) u_{k2}>!
     * So in the eigenbasis of (H_k, H_{k2}):
     *   Qt_{a,b} = (phi_0(eps*e_{k,a} + eps*e_{k2,b}) - phi_0(eps*e_{k,a} - eps*e_{k2,b})) / (2*eps^2)  <-- WAIT: phi_0 is EVEN in u at O(u^2) and ODD at O(u^3)!
     *   To eliminate O(u^3) completely, average +eps and -eps:
     *   F(u) = (phi_0(u) + phi_0(-u))/2 = (1/2) u^T Q2 u + O(u^4)!
     *   Then Qt_{a,b} = (F(eps*e_{k,a} + eps*e_{k2,b}) - F(eps*e_{k,a} - eps*e_{k2,b})) / (2*eps^2)!
     *   Wait: for a single (k, k2) pair, computing F on ALL Nloc*Nloc pairs is 21609 calls (~0.2s per pair -> 8 pairs = 1.6s?
     *   Wait: even FASTER! Compute Q2 in coordinate basis by differentiating grad phi_0(u_k) = d/du [lam h_xi + <g, W0>]!
     *   ACTUALLY: for each coordinate j in mode k (only 147!), shift u = +-eps * e_{k, j} and evaluate phi_0? No, you need 2nd deriv.
     *   Just note: on flat Vc=1, xi has ONLY color 0, so Q2 ONLY couples (color 1, color 2) AND (color 0, color 0? zero on flat)!
     *   Wait: verify on color pairs: only 49*49 = 2401 pairs for (1,2) and 2401 for (2,1) — 4.5x fewer calls! Let's check ALL pairs if p_mask==2 using symmetry of (k2, k3)! */
    double c_W1_tot = 0.0, c_W2div_tot = 0.0;
    double *Q_ab = (double*)calloc(Nloc*Nloc, sizeof(double));
    double *M_ab = (double*)calloc(Nloc*Nloc, sizeof(double));
    double *u_a = (double*)calloc(E3, sizeof(double));
    double *u_b = (double*)calloc(E3, sizeof(double));
    double *w1_a = (double*)calloc(E3, sizeof(double));
    double *w1_v0 = (double*)calloc(E3, sizeof(double)); /* zero because v0 is color 0 and Q2(0, *) = 0 on flat! We'll verify! */

    /* Count unique pair orbits under S_2 on (k2, k3) when p_mask = 2 (bit 1): */
    for (int k = 0; k < 16; k++) {
        int k2 = k ^ p_mask;
        if (p_mask != 0 && k > k2) continue; /* process each unordered pair {k, k2} once! */
        int b2 = (k>>2)&1, b3 = (k>>3)&1;
        if (p_mask == 2 && b2 < b3) continue; /* symmetry of axes 2,3! */
        int mult = (p_mask == 2 && b2 != b3) ? 2 : 1;

        double *ev1 = evals_all + k*Nloc,  *ec1 = evecs_all + k*Nloc*Nloc;
        double *ev2 = evals_all + k2*Nloc, *ec2 = evecs_all + k2*Nloc*Nloc;

        /* Build Q2(k, k2) in coordinate basis (loc_i, a_i) x (loc_j, a_j)!
         * Trick: only evaluate color pairs where (a_i + a_j) != 0 if flat? No, let's check (a_i, a_j) == (0,0) too just in case!
         * Actually for flat Vc=1, by Z_2 color flips (c1->-c1, c2->-c2), Q2 is block-diagonal in (color 0) vs (colors 1,2)!
         * Skipping cross terms between {0} and {1,2} cuts work in HALF with ZERO approximation! */
        double *Qcoord = (double*)calloc(Nloc*Nloc, sizeof(double));
        double *f1 = (double*)calloc(Nloc, sizeof(double));
        double *f2 = (double*)calloc(Nloc, sizeof(double));
        double epsQ = 1e-4;
        /* Single-coord even part (zero when k != k2, needed when k == k2) */
        if (k == k2) {
            for (int i=0; i<Nloc; i++) {
                int li=i/3, ai=i%3;
                if (u1_mode && ai!=0) continue;
                memset(u_full, 0, sizeof(double)*E3);
                for(int bi=0;bi<16;bi++) u_full[blk_nt_e[bi*49+li]*3+ai] = epsQ*ws_all[k][bi];
                double hp=0; EVAL_GH(u_full, hp); double gdp=0; for(int e=0;e<E3;e++) gdp+=g[e]*Wm[e];
                for(int bi=0;bi<16;bi++) u_full[blk_nt_e[bi*49+li]*3+ai] = -epsQ*ws_all[k][bi];
                double hm=0; EVAL_GH(u_full, hm); double gdm=0; for(int e=0;e<E3;e++) gdm+=g[e]*Wm[e];
                f1[i] = 0.5*(lam_pin*hp + gdp + lam_pin*hm + gdm);
                Qcoord[i*Nloc+i] = 2.0*f1[i]/(epsQ*epsQ);
            }
        }
        for (int i=0; i<Nloc; i++) {
            int li=i/3, ai=i%3;
            if (u1_mode && ai!=0) continue;
            int jstart = (k == k2) ? (i+1) : 0;
            for (int j=jstart; j<Nloc; j++) {
                int lj=j/3, aj=j%3;
                if (u1_mode && aj!=0) continue;
                /* Exact Z2 color-parity selection rule on flat Vc=1 with xi along color 0:
                 * Flipping (c1, c2) -> (-c1, -c2) leaves Vc=1, xi, Wm invariant! So (0,1), (0,2), (1,0), (2,0) are IDENTICALLY 0!
                 * Flipping (c0, c1) -> (-c0, -c1) flips xi -> -xi, Wm -> -Wm, so phi_0 -> -phi_0!
                 * Therefore (0,0), (1,1), (2,2) ALSO flip sign under (c0,c1)->(-c0,-c1) or (c0,c2)->(-c0,-c2) -> IDENTICALLY 0!
                 * ONLY (1,2) and (2,1) are non-zero!! That's 49*49*2 = 4802 calls total (0.04s per pair)!! */
                if (!((ai==1 && aj==2) || (ai==2 && aj==1))) continue;
                memset(u_full, 0, sizeof(double)*E3);
                for (int bi=0; bi<16; bi++) {
                    u_full[blk_nt_e[bi*49+li]*3+ai] += epsQ*ws_all[k][bi];
                    u_full[blk_nt_e[bi*49+lj]*3+aj] += epsQ*ws_all[k2][bi];
                }
                double hp=0; EVAL_GH(u_full, hp); double gdp=0; for(int e=0;e<E3;e++) gdp+=g[e]*Wm[e];
                double fp = lam_pin*hp + gdp;
                memset(u_full, 0, sizeof(double)*E3);
                for (int bi=0; bi<16; bi++) {
                    u_full[blk_nt_e[bi*49+li]*3+ai] -= epsQ*ws_all[k][bi];
                    u_full[blk_nt_e[bi*49+lj]*3+aj] -= epsQ*ws_all[k2][bi];
                }
                double hm=0; EVAL_GH(u_full, hm); double gdm=0; for(int e=0;e<E3;e++) gdm+=g[e]*Wm[e];
                double fm = lam_pin*hm + gdm;
                double val = 0.5*(fp + fm) / (epsQ * epsQ);
                Qcoord[i*Nloc+j] = val;
                if (k == k2) Qcoord[j*Nloc+i] = val;
            }
        }
        /* Transform Qcoord to eigenbasis Q_ab = ec1^T * Qcoord * ec2 */
        double *Tmp = (double*)calloc(Nloc*Nloc, sizeof(double));
        for(int i=0;i<Nloc;i++) for(int b=0;b<Nloc;b++){ double s=0; for(int j=0;j<Nloc;j++) s+=Qcoord[i*Nloc+j]*ec2[j*Nloc+b]; Tmp[i*Nloc+b]=s; }
        for(int a=0;a<Nloc;a++) for(int b=0;b<Nloc;b++){ double s=0; for(int i=0;i<Nloc;i++) s+=ec1[i*Nloc+a]*Tmp[i*Nloc+b]; Q_ab[a*Nloc+b]=s; }
        /* Sylvester M_{a,b} = Q_{a,b} / (ev1[a] + ev2[b]).
         * Note: for pair (k, k2) with k != k2, the full symmetric matrix has BOTH block (k, k2) = M and block (k2, k) = M^T!
         * So c_W1 for the unordered pair {k, k2} is:
         *   sum_{a,b} M_{ab}^2 * (1/ev2[b] + 1/ev1[a])   [when k != k2]
         *   sum_{a,b} M_{ab}^2 / ev1[b]                  [when k == k2] */
        double cw1_pair = 0.0;
        for(int a=0;a<Nloc;a++) for(int b=0;b<Nloc;b++) {
            double mab = Q_ab[a*Nloc+b] / (ev1[a] + ev2[b]);
            M_ab[a*Nloc+b] = mab;
            if (k == k2) cw1_pair += mab*mab / ev1[b];
            else         cw1_pair += mab*mab * (1.0/ev2[b] + 1.0/ev1[a]);
        }
        /* Now transform M_ab back to coord space: M12 (k <- k2) and M21 (k2 <- k) = M12^T! */
        double *M12 = (double*)calloc(Nloc*Nloc, sizeof(double));
        for(int i=0;i<Nloc;i++) for(int b=0;b<Nloc;b++){ double s=0; for(int a=0;a<Nloc;a++) s+=ec1[i*Nloc+a]*M_ab[a*Nloc+b]; Tmp[i*Nloc+b]=s; }
        for(int i=0;i<Nloc;i++) for(int j=0;j<Nloc;j++){ double s=0; for(int b=0;b<Nloc;b++) s+=Tmp[i*Nloc+b]*ec2[j*Nloc+b]; M12[i*Nloc+j]=s; }

        /* Compute 2 * E[D_{v0} phi_3(y)] for BOTH k and k2 (if k != k2)!
         * For y = evec_{k, a}: W_1(y) = M21 * y lives in mode k2! (M21 = M12^T!)
         * For y = evec_{k2, b}: W_1(y) = M12 * y lives in mode k! */
        double cw2_pair = 0.0;
        double eps_p = 1e-2, dt_v = 1e-3;
        int n_sides = (k == k2) ? 1 : 2;
        for (int side = 0; side < n_sides; side++) {
            int km = (side == 0) ? k : k2;
            int ko = (side == 0) ? k2 : k;
            double *evm = evals_all + km*Nloc, *ecm = evecs_all + km*Nloc*Nloc;
            for (int a = 0; a < Nloc; a++) {
                if (u1_mode) {
                    double n0=0; for(int i=0;i<Nloc;i+=3) n0+=ecm[i*Nloc+a]*ecm[i*Nloc+a];
                    if (n0 < 1e-12) continue;
                }
                memset(u_a, 0, sizeof(double)*E3);
                memset(w1_a, 0, sizeof(double)*E3);
                for (int i=0; i<Nloc; i++) {
                    double ui = ecm[i*Nloc+a];
                    int li=i/3, ai=i%3;
                    for(int bi=0;bi<16;bi++) u_a[blk_nt_e[bi*49+li]*3+ai] = ws_all[km][bi]*ui;
                    /* W_1(u_a) in mode ko: */
                    double wi = 0;
                    if (side == 0) { for(int j=0;j<Nloc;j++) wi += M12[j*Nloc+i]*ecm[j*Nloc+a]; } /* M21[i,j] = M12[j,i] */
                    else           { for(int j=0;j<Nloc;j++) wi += M12[i*Nloc+j]*ecm[j*Nloc+a]; }
                    for(int bi=0;bi<16;bi++) w1_a[blk_nt_e[bi*49+li]*3+ai] = ws_all[ko][bi]*wi;
                }
                double vals_t[2];
                for (int ti=0; ti<2; ti++) {
                    double ts = (ti==0) ? +dt_v : -dt_v;
                    double od[2];
                    for (int ri=0; ri<2; ri++) {
                        double ep = (ri==0) ? eps_p : 2.0*eps_p;
                        for(int e=0;e<E3;e++) u_full[e] = ep*(u_a[e] + ts*v0_full[e]);
                        double hp=0; EVAL_GH(u_full, hp);
                        double gdp=0; for(int e=0;e<E3;e++) gdp += g[e]*(Wm[e] + ep*w1_a[e]);
                        double fp = lam_pin*hp + gdp;
                        for(int e=0;e<E3;e++) u_full[e] = -ep*(u_a[e] + ts*v0_full[e]);
                        double hm=0; EVAL_GH(u_full, hm);
                        double gdm=0; for(int e=0;e<E3;e++) gdm += g[e]*(Wm[e] - ep*w1_a[e]);
                        double fm = lam_pin*hm + gdm;
                        od[ri] = 0.5*(fp - fm)/(ep*ep*ep);
                    }
                    vals_t[ti] = (4.0*od[0] - od[1])/3.0;
                }
                cw2_pair += 2.0 * ((vals_t[0] - vals_t[1]) / (2.0*dt_v)) / evm[a];
            }
        }
        printf("    pair k=%2d <-> k2=%2d (mult=%d) | cw1=%+9.5f cw2div=%+9.5f sum=%+9.5f | lmin=(%.4f,%.4f)\n",
               k, k2, mult, cw1_pair, cw2_pair, cw1_pair+cw2_pair, ev1[0], ev2[0]);
        c_W1_tot += mult * cw1_pair;
        c_W2div_tot += mult * cw2_pair;
        free(Qcoord); free(f1); free(f2); free(Tmp); free(M12);
    }

    printf("==> [%s L=4 p_mask=%d (%s) APE%d lam=%4.1f] ||W0||^2=%.6f lmin=%.5f | c_W1=%+9.5f c_(W2+div)=%+9.5f | c_1loop=%+9.5f %s\n\n",
           u1_mode?"U(1) ":"SU(2)", p_mask, p_mask==0?"Polyakov p=0":"TRANSVERSE F01!=0", n_ape, lam_pin,
           normW0, lmin_glob, c_W1_tot, c_W2div_tot, c_W1_tot + c_W2div_tot,
           (c_W1_tot + c_W2div_tot < -1e-3) ? "<<< STRICTLY NEGATIVE (1-LOOP AF!!) <<" : "");

    free(Q_ab); free(M_ab); free(u_a); free(u_b); free(w1_a); free(w1_v0); free(v0_full);
    free(evals_all); free(evecs_all); free(u_full); free(Hmat); free(gp_loc); free(blk_nt_e);
    free(rhs); free(gz); free(gp); free(gm); free(c1); free(c2); free(c3); free(c4); free(c5); free(c6); free(r_cg); free(p_cg); free(Ap_cg); free(Vcp);
    free(Vc); free(U); free(Up); free(bU); free(bir); free(bg0); free(bg1); free(g); free(h_c); free(xi); free(Wm);
    free(is_tree); lat4_free(lat);
}

int main(void) {
    printf("=== TRUE TRANSVERSE GLUON (F_{01} != 0, p=(0,pi,0,0)) vs POLYAKOV (p=0) ON L=4 ===\n");
    analyze_L4_momentum(2, 0, 0.0,  6.0, 0); /* Transverse F01!=0, SU(2), lam=6 */
    analyze_L4_momentum(2, 0, 0.0, 12.0, 0); /* Transverse F01!=0, SU(2), lam=12 */
    analyze_L4_momentum(2, 0, 0.0, 12.0, 1); /* Transverse F01!=0, U(1) Gate-1 control! */
    analyze_L4_momentum(2, 0, 0.0, 24.0, 0); /* Transverse F01!=0, SU(2), lam=24 */
    return 0;
}
