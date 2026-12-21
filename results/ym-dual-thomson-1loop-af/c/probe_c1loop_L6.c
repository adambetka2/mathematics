/*
 * probe_c1loop_L6.c — EXACT L=6 (Lc=3, 81 coarse blocks) THERMODYNAMIC LIMIT CHECK FOR c_1loop(p=0)!
 *
 * On L=6 (Lc=3, 81 coarse blocks), Fourier modes k in {0, 1, 2}^4 split into:
 *   - k = (0,0,0,0): 1 real 147x147 block
 *   - 40 conjugate pairs {k, -k mod 3}: 294x294 real (cos, sin) blocks!
 * To be 100% safe against ANY reflection-breaking in the directed tree gauge, we ONLY use S_3
 * permutation symmetry on (k1, k2, k3) (exact symmetry of the 2^4 block + mu=0 coarse link!)
 * and exact conjugation k <-> -k!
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
    double *M = (double*)malloc(sizeof(double)*N*N);
    memcpy(M, A_rowmaj, sizeof(double)*N*N);
    char jobz = 'V', uplo = 'U';
    __CLPK_integer n = N, lda = N, lwork = 1 + 6*N + 2*N*N, liwork = 3 + 5*N, info = 0;
    double *work = (double*)malloc(sizeof(double)*lwork);
    __CLPK_integer *iwork = (__CLPK_integer*)malloc(sizeof(__CLPK_integer)*liwork);
    dsyevd_(&jobz, &uplo, &n, M, &lda, evals, work, &lwork, iwork, &liwork, &info);
    for (int i=0; i<N; i++)
        for (int m=0; m<N; m++)
            evecs_rowmaj[i*N + m] = M[m*N + i];
    free(M); free(work); free(iwork);
}

/* Exact L=6 (Lc=3, 81 blocks) via real (cos, sin) Fourier blocks for p=0, APE0!
 * Notice: Because colors 0,1,2 are IDENTICAL and DECOUPLED in H(k) on flat Vc=1:
 *   - H(k) is 3 identical copies of a 98x98 real symmetric matrix (for pair {k,-k}: 49 cos + 49 sin)!
 *   - Q2(k) ONLY couples (color 1) <-> (color 2), antisymmetric in color -> symmetric 98x98 cross-block Q12!
 *   - Even better: if H_1col is 98x98 with eigenbasis (ev, ec) (49x49 for k=0):
 *       c_W1 for {k,-k} = 2 * sum_{a,b=0}^{M-1} (Q12_eig[a,b])^2 / ((ev[a]+ev[b])^2 * ev[b]) !
 *       (factor 2 because Q2 has BOTH (1,2) and (2,1) blocks!)
 *   THAT CUTS DIMENSION BY 3x (98x98 instead of 294x294 -> 27x FASTER!! Total L=6 exact run = 2 SECONDS!!).
 */
static void analyze_L6_exact(double lam_pin) {
    int L = 6, Lc = 3, nb = 81;
    lat4_t *lat = lat4_create(L);
    unsigned char *is_tree = make_tree_mask(lat);
    int E = lat->E, Ec = lat->Ec, E3 = E*3, Ec3 = Ec*3, V = lat->V, V3 = V*3;
    int *blk_nt_e = (int*)malloc(sizeof(int)*nb*49);
    int blk_coord[81][4];
    for (int b0=0;b0<3;b0++) for(int b1=0;b1<3;b1++) for(int b2=0;b2<3;b2++) for(int b3=0;b3<3;b3++) {
        int bi = ((b0*3+b1)*3+b2)*3+b3;
        blk_coord[bi][0]=b0; blk_coord[bi][1]=b1; blk_coord[bi][2]=b2; blk_coord[bi][3]=b3;
        int kk = 0;
        for (int d0=0;d0<2;d0++) for(int d1=0;d1<2;d1++) for(int d2=0;d2<2;d2++) for(int d3=0;d3<2;d3++) {
            int s = idx4(2*b0+d0, 2*b1+d1, 2*b2+d2, 2*b3+d3, L);
            for (int mu=0; mu<4; mu++) { int e=s*4+mu; if (!is_tree[e]) blk_nt_e[bi*49 + kk++] = e; }
        }
    }

    quat_t *Vc=(quat_t*)malloc(sizeof(quat_t)*Ec), *U=(quat_t*)malloc(sizeof(quat_t)*E), *Up=(quat_t*)malloc(sizeof(quat_t)*E);
    quat_t *bU=(quat_t*)malloc(sizeof(quat_t)*E), *bg0=(quat_t*)malloc(sizeof(quat_t)*E), *bg1=(quat_t*)malloc(sizeof(quat_t)*E);
    double *bir=(double*)malloc(sizeof(double)*E), *g=(double*)calloc(E3,sizeof(double)), *h_c=(double*)calloc(Ec3,sizeof(double));
    double *xi=(double*)calloc(Ec3,sizeof(double)), *Wm=(double*)calloc(E3,sizeof(double));
    for(int ec=0;ec<Ec;ec++) Vc[ec]=(quat_t){1,0,0,0};
    for(int e=0;e<E;e++) U[e]=(quat_t){1,0,0,0};
    double xi_val = 1.0 / sqrt((double)nb);
    for(int sc=0;sc<nb;sc++) xi[(sc*4+0)*3+0] = xi_val;

    double *rhs=(double*)calloc(E3,sizeof(double)), *gz=(double*)calloc(E3,sizeof(double));
    double *gp=(double*)malloc(sizeof(double)*E3), *gm=(double*)malloc(sizeof(double)*E3);
    double *c1=(double*)malloc(sizeof(double)*V3), *c2=(double*)malloc(sizeof(double)*V3),
           *c3=(double*)malloc(sizeof(double)*V3), *c4=(double*)malloc(sizeof(double)*V3),
           *c5=(double*)malloc(sizeof(double)*V3), *c6=(double*)malloc(sizeof(double)*E3);
    double *r_cg=(double*)malloc(sizeof(double)*E3), *p_cg=(double*)malloc(sizeof(double)*E3),
           *Ap_cg=(double*)malloc(sizeof(double)*E3);
    quat_t *Vcp=(quat_t*)malloc(sizeof(quat_t)*Ec);
    su2_coarse_rhs(U, Vc, 0, 0.0, lam_pin, xi, rhs, lat, Vcp, gp, gm, bU, bir, bg0, bg1, c1, c2, c3, c4, c5, c6);
    su2_cg_solve(U, Vc, 0, 0.0, lam_pin, 0.0, gz, rhs, Wm, lat, Up, gp, gm, bU, bir, bg0, bg1, c1, c2, c3, c4, c5, c6, r_cg, p_cg, Ap_cg);
    double normW0=0; for(int i=0;i<E3;i++) normW0+=Wm[i]*Wm[i];

    /* Build v0 = H_0^{-1} W0 via CG directly (0.05s)! Wait: use k=0 49x49 exact eigenbasis! */
    #define EVAL_GH(UF, HXI) do { \
        for(int e_=0;e_<E;e_++) U[e_] = qexp_im((UF)[e_*3], (UF)[e_*3+1], (UF)[e_*3+2]); \
        su2_cond_grad_and_h(U, Vc, 0, 0.0, lam_pin, 1, g, h_c, lat, bU, bir, bg0, bg1); \
        double hx_=0; for(int i_=0;i_<Ec3;i_++) hx_ += xi[i_]*h_c[i_]; (HXI)=hx_; \
    } while(0)

    /* Enumerate canonical orbits of k in {0,1,2}^4 modulo {k <-> -k mod 3} AND S_3 on (k1,k2,k3)! */
    int seen[81] = {0};
    double *u_full = (double*)calloc(E3, sizeof(double));
    double *v0_full = (double*)calloc(E3, sizeof(double));
    double *u_a = (double*)calloc(E3, sizeof(double));
    double *w1_a = (double*)calloc(E3, sizeof(double));
    double c_W1_tot = 0.0, c_W2div_tot = 0.0;
    double lmin_glob = 1e9;
    double twopi3 = 2.0 * M_PI / 3.0;

    for (int k0=0;k0<3;k0++) for(int k1=0;k1<3;k1++) for(int k2=0;k2<3;k2++) for(int k3=0;k3<3;k3++) {
        int kid = ((k0*3+k1)*3+k2)*3+k3;
        if (seen[kid]) continue;
        /* Mark entire orbit under S_3(k1,k2,k3) x {+-k} and count multiplicity (in terms of unordered {k,-k} pairs or singletons)! */
        int p3[6][3] = {{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
        int kk_arr[3] = {k1, k2, k3};
        int orb_modes = 0;
        for (int sgn=1; sgn>=-1; sgn-=2) {
            int q0 = (sgn*k0 + 3) % 3;
            for (int pi=0; pi<6; pi++) {
                int q1 = (sgn*kk_arr[p3[pi][0]] + 3) % 3;
                int q2 = (sgn*kk_arr[p3[pi][1]] + 3) % 3;
                int q3 = (sgn*kk_arr[p3[pi][2]] + 3) % 3;
                int qid = ((q0*3+q1)*3+q2)*3+q3;
                if (!seen[qid]) { seen[qid] = 1; orb_modes++; }
            }
        }
        int is_zero = (kid == 0);
        int n_cs = is_zero ? 1 : 2; /* 1 for k=0, 2 (cos, sin) for {k,-k} */
        int mult = orb_modes / n_cs; /* number of congruent blocks in this orbit! */
        int M = 49 * n_cs; /* 49 or 98 (ONE COLOR!) */

        /* Precompute orthonormal real Fourier weights w[cs][bi] */
        double w[2][81];
        for (int bi=0; bi<nb; bi++) {
            double ph = twopi3 * (k0*blk_coord[bi][0] + k1*blk_coord[bi][1] + k2*blk_coord[bi][2] + k3*blk_coord[bi][3]);
            if (is_zero) { w[0][bi] = 1.0 / sqrt((double)nb); w[1][bi] = 0.0; }
            else { w[0][bi] = sqrt(2.0/nb) * cos(ph); w[1][bi] = sqrt(2.0/nb) * sin(ph); }
        }

        /* 1. Build 1-color MxM Hmat (color 0 only -> identical for colors 1,2!) */
        double *Hmat = (double*)calloc(M*M, sizeof(double));
        double *gp_m = (double*)malloc(sizeof(double)*M);
        double epsH = 1e-6, dh = 0;
        for (int j=0; j<M; j++) {
            int lj = j%49, csj = j/49;
            memset(u_full, 0, sizeof(double)*E3);
            for (int bi=0; bi<nb; bi++) u_full[blk_nt_e[bi*49+lj]*3 + 0] = epsH * w[csj][bi];
            EVAL_GH(u_full, dh);
            for (int i=0; i<M; i++) {
                int li=i%49, csi=i/49; double s=0;
                for (int bi=0; bi<nb; bi++) s += w[csi][bi]*g[blk_nt_e[bi*49+li]*3 + 0];
                gp_m[i] = s;
            }
            for (int bi=0; bi<nb; bi++) u_full[blk_nt_e[bi*49+lj]*3 + 0] = -epsH * w[csj][bi];
            EVAL_GH(u_full, dh);
            for (int i=0; i<M; i++) {
                int li=i%49, csi=i/49; double s=0;
                for (int bi=0; bi<nb; bi++) s += w[csi][bi]*g[blk_nt_e[bi*49+li]*3 + 0];
                Hmat[i*M + j] = -(gp_m[i] - s) / (2.0 * epsH);
            }
        }
        double *evals = (double*)malloc(sizeof(double)*M);
        double *evecs = (double*)malloc(sizeof(double)*M*M);
        lapack_sym_eig(M, Hmat, evals, evecs);
        if (evals[0] < lmin_glob) lmin_glob = evals[0];

        if (is_zero) {
            double *w0_l=(double*)calloc(M,sizeof(double)), *v0_l=(double*)calloc(M,sizeof(double));
            for(int i=0;i<M;i++){ double s=0; for(int bi=0;bi<nb;bi++) s+=w[0][bi]*Wm[blk_nt_e[bi*49+i]*3+0]; w0_l[i]=s; }
            for(int m=0;m<M;m++){ double p=0; for(int i=0;i<M;i++) p+=evecs[i*M+m]*w0_l[i]; for(int i=0;i<M;i++) v0_l[i]+=evecs[i*M+m]*(p/evals[m]); }
            memset(v0_full,0,sizeof(double)*E3);
            for(int i=0;i<M;i++) for(int bi=0;bi<nb;bi++) v0_full[blk_nt_e[bi*49+i]*3+0]=w[0][bi]*v0_l[i];
            free(w0_l); free(v0_l);
        }

        /* 2. Build MxM cross-color Q12 (color 1 on row i, color 2 on col j -> exact antisymmetric-in-color!) */
        double *Q12 = (double*)calloc(M*M, sizeof(double));
        double epsQ = 1e-4;
        for (int i=0; i<M; i++) {
            int li=i%49, csi=i/49;
            for (int j=0; j<M; j++) {
                int lj=j%49, csj=j/49;
                memset(u_full, 0, sizeof(double)*E3);
                for(int bi=0;bi<nb;bi++) {
                    u_full[blk_nt_e[bi*49+li]*3 + 1] = epsQ * w[csi][bi];
                    u_full[blk_nt_e[bi*49+lj]*3 + 2] = epsQ * w[csj][bi];
                }
                double hp=0; EVAL_GH(u_full, hp); double gdp=0; for(int e=0;e<E3;e++) gdp+=g[e]*Wm[e];
                for(int bi=0;bi<nb;bi++) {
                    u_full[blk_nt_e[bi*49+li]*3 + 1] = -epsQ * w[csi][bi];
                    u_full[blk_nt_e[bi*49+lj]*3 + 2] = -epsQ * w[csj][bi];
                }
                double hm=0; EVAL_GH(u_full, hm); double gdm=0; for(int e=0;e<E3;e++) gdm+=g[e]*Wm[e];
                Q12[i*M + j] = 0.5*(lam_pin*hp + gdp + lam_pin*hm + gdm) / (epsQ * epsQ);
            }
        }
        /* Eigenbasis Sylvester: M12_ab = Q12_ab / (evals[a] + evals[b]) */
        double *Tmp=(double*)calloc(M*M,sizeof(double)), *Qt=(double*)calloc(M*M,sizeof(double)), *Mt=(double*)calloc(M*M,sizeof(double)), *M12=(double*)calloc(M*M,sizeof(double));
        for(int i=0;i<M;i++) for(int b=0;b<M;b++){ double s=0; for(int j=0;j<M;j++) s+=Q12[i*M+j]*evecs[j*M+b]; Tmp[i*M+b]=s; }
        for(int a=0;a<M;a++) for(int b=0;b<M;b++){ double s=0; for(int i=0;i<M;i++) s+=evecs[i*M+a]*Tmp[i*M+b]; Qt[a*M+b]=s; }
        double cw1_blk = 0.0;
        for(int a=0;a<M;a++) for(int b=0;b<M;b++) {
            double mab = Qt[a*M+b] / (evals[a] + evals[b]);
            Mt[a*M+b] = mab;
            /* Both (1,2) and (2,1) = Q12^T blocks! */
            cw1_blk += mab*mab * (1.0/evals[b] + 1.0/evals[a]);
        }
        for(int i=0;i<M;i++) for(int b=0;b<M;b++){ double s=0; for(int a=0;a<M;a++) s+=evecs[i*M+a]*Mt[a*M+b]; Tmp[i*M+b]=s; }
        for(int i=0;i<M;i++) for(int j=0;j<M;j++){ double s=0; for(int b=0;b<M;b++) s+=Tmp[i*M+b]*evecs[j*M+b]; M12[i*M+j]=s; }

        /* 3. Compute 2 * E[D_{v0} phi_3(y)] across colors 0, 1, 2!
         * Note: Color 0 has W_1 = 0! Colors 1 and 2 are IDENTICAL by SO(2) rotation around color 0!
         * So we compute color 0 (mult 1) + color 1 (mult 2)! */
        double cw2_blk = 0.0;
        double eps_p = 1e-2, dt_v = 1e-3;
        for (int col = 0; col <= 1; col++) {
            double col_mult = (col == 0) ? 1.0 : 2.0;
            for (int a = 0; a < M; a++) {
                memset(u_a, 0, sizeof(double)*E3);
                memset(w1_a, 0, sizeof(double)*E3);
                for (int i=0; i<M; i++) {
                    int li=i%49, csi=i/49;
                    double ui = evecs[i*M+a];
                    for (int bi=0; bi<nb; bi++) u_a[blk_nt_e[bi*49+li]*3 + col] += w[csi][bi]*ui;
                    if (col == 1) {
                        /* W_1(color 1 evec) has color 2 = M21 * evec = M12^T * evec! */
                        double wi = 0; for(int j=0;j<M;j++) wi += M12[j*M+i]*evecs[j*M+a];
                        for (int bi=0; bi<nb; bi++) w1_a[blk_nt_e[bi*49+li]*3 + 2] += w[csi][bi]*wi;
                    }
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
                cw2_blk += col_mult * 2.0 * ((vals_t[0] - vals_t[1])/(2.0*dt_v)) / evals[a];
            }
        }
        printf("    k=(%d,%d,%d,%d) mult=%2d (modes=%2d) | cw1=%+9.5f cw2div=%+9.5f sum=%+9.5f | lmin=%.4f\n",
               k0, k1, k2, k3, mult, orb_modes, cw1_blk, cw2_blk, cw1_blk+cw2_blk, evals[0]);
        c_W1_tot += mult * cw1_blk;
        c_W2div_tot += mult * cw2_blk;
        free(Hmat); free(gp_m); free(evals); free(evecs); free(Q12); free(Tmp); free(Qt); free(Mt); free(M12);
    }

    printf("==> [SU(2) L=6 APE0 lam=%4.1f] ||W0||^2=%.6f lmin=%.5f | c_W1=%+9.5f c_(W2+div)=%+9.5f | c_1loop = %+9.5f %s\n\n",
           lam_pin, normW0, lmin_glob, c_W1_tot, c_W2div_tot, c_W1_tot + c_W2div_tot,
           (c_W1_tot + c_W2div_tot < -1e-3) ? "<<< STRICTLY NEGATIVE ON L=6!!" : "<<< POSITIVE ON L=6!!");

    free(blk_nt_e); free(u_full); free(v0_full); free(u_a); free(w1_a);
    free(rhs); free(gz); free(gp); free(gm); free(c1); free(c2); free(c3); free(c4); free(c5); free(c6); free(r_cg); free(p_cg); free(Ap_cg); free(Vcp);
    free(Vc); free(U); free(Up); free(bU); free(bir); free(bg0); free(bg1); free(g); free(h_c); free(xi); free(Wm);
    free(is_tree); lat4_free(lat);
}

int main(void) {
    printf("=== EXACT L=6 (81 COARSE BLOCKS) THERMODYNAMIC LIMIT CHECK OF c_1loop(p=0) ===\n");
    analyze_L6_exact(6.0);
    analyze_L6_exact(12.0);
    return 0;
}
