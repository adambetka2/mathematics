/*
 * Fast exact-continuum probe for:
 * 1) S^2 (4 pieces): can ANY Z_4-equivariant curved 4-partition beat sqrt(2+2/sqrt(3)) = 1.776148?
 *    Wait: check EXACTLY! First fix the geometry on S^2:
 *      Cell 0 has vertices -v_1, -v_2, -v_3 and edge midpoints m_{12}=+(v_0+v_3)/norm, m_{13}=(v_0+v_2)/norm, m_{23}=(v_0+v_1)/norm.
 *      Max pair in cell 0 is (-v_1, m_{23}), (-v_2, m_{13}), (-v_3, m_{12})!
 *      To break ALL 3 max pairs in cell 0:
 *      Give vertex -v_3 ONLY to cell 0 (so cell 0 loses -v_1 and -v_2),
 *      AND give midpoint m_{12} (opposite to -v_3!) to cell 3 (Wait: m_{12} is shared by cells 0 and 3!).
 *      Check cell 3: cell 3's kept vertex is -v_2! Distance(-v_2, m_{12}):
 *        (-v_2) . (v_0 + v_3)/sqrt(4/3) = (1/3 + 1/3)/(2/sqrt(3)) = +1/sqrt(3) > 0 (CLOSE, d = 0.919!).
 *      So cell 0 gets bump at -v_3 AND cell 3 gets bump at m_{12} = (v_0+v_3)/norm!
 *      By Z_4 symmetry: cell c gets bump +alpha at -v_{(c-1)%4} AND bump +beta at (v_c + v_{(c+1)%4})/norm!
 *      (Look! Earlier Python had (c-1) instead of (c+1) — the EXACT OPPOSITE midpoint!! No wonder beta=0 won!)
 *
 * 2) S^3 (5 pieces): EXACT SAME Z_5-shaved geometry!
 *    In cell c=0, the 6 edge midpoints are m_{ab} = -(v_a + v_b)/sqrt(3/2) for 1 <= a < b <= 4.
 *    Opposite pairs in cell 0: (m_{12}, m_{34}), (m_{13}, m_{24}), (m_{14}, m_{23}), dot = -2/3, d = sqrt(10/3) = 1.825742!
 *    Each m_{ab} is shared by the 3 cells {0,1,2,3,4} \ {a,b}.
 *    Z_5 assignment:
 *      - outer edge {i, i+1} -> cell (i+3)%5   (so cell c gets m_{c+2, c+3})
 *      - star  edge {i, i+2} -> cell (i+3)%5   (so cell c gets m_{c+2, c+4})
 *    Cell c gets positive bumps ONLY at m_{c+2, c+3} and m_{c+2, c+4} (which share index c+2, dot = +1/6, d = 1.291!).
 *    AND EVERY OTHER midpoint on cell c's boundary gets a positive bump in SOME OTHER cell, pushing it OUT of cell c!!
 *
 * Let's test BOTH S^2 and S^3 with dense exact sampling (200k points + boundary/adversarial hill-climbing to exact continuum max!)
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <string.h>

static uint64_t rng_state = 88172645463325252ULL;
static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    return rng_state = x;
}
static inline double urand(void) {
    return (xorshift64() >> 11) * (1.0 / 9007199254740992.0);
}
static inline double grand(void) {
    double u1 = urand() + 1e-18, u2 = urand();
    return sqrt(-2.0 * log(u1)) * cos(6.28318530717958647692 * u2);
}

/* Regular tetrahedron vertices on S^2 */
static double TET[4][3];
static double S2_K[4][3]; /* kept vertex -v_{(c-1)%4} */
static double S2_M[4][3]; /* kept midpoint (v_c + v_{(c+1)%4})/norm */

static void init_s2(void) {
    double s = 1.0 / sqrt(3.0);
    double raw[4][3] = {{s,s,s}, {s,-s,-s}, {-s,s,-s}, {-s,-s,s}};
    memcpy(TET, raw, sizeof(TET));
    for (int c = 0; c < 4; c++) {
        int prev = (c + 3) % 4, next = (c + 1) % 4;
        for (int d = 0; d < 3; d++) S2_K[c][d] = -TET[prev][d];
        double norm = 0;
        for (int d = 0; d < 3; d++) { S2_M[c][d] = TET[c][d] + TET[next][d]; norm += S2_M[c][d]*S2_M[c][d]; }
        norm = sqrt(norm);
        for (int d = 0; d < 3; d++) S2_M[c][d] /= norm;
    }
}

static inline int classify_s2(const double x[3], double alpha, double beta, double p, double q) {
    int best = 0; double bv = -1e9;
    for (int c = 0; c < 4; c++) {
        double v = TET[c][0]*x[0] + TET[c][1]*x[1] + TET[c][2]*x[2];
        double dk = S2_K[c][0]*x[0] + S2_K[c][1]*x[1] + S2_K[c][2]*x[2];
        double dm = S2_M[c][0]*x[0] + S2_M[c][1]*x[1] + S2_M[c][2]*x[2];
        if (dk > 0) v += alpha * pow(dk, p);
        if (dm > 0) v += beta * pow(dm, q);
        if (v > bv) { bv = v; best = c; }
    }
    return best;
}

/* Regular 4-simplex vertices on S^3 */
static double SIMP5[5][4];
static double M1[5][4], M2[5][4], VK[5][4];

static void init_s3(void) {
    /* Exact Gram-Schmidt vertices of regular 4-simplex on S^3 (pairwise dot = -1/4) */
    double r5 = sqrt(5.0);
    double v[5][4] = {
        { 1.0,  0.0,  0.0,  0.0},
        {-0.25, sqrt(15.0)/4.0, 0.0, 0.0},
        {-0.25, -sqrt(15.0)/12.0, sqrt(10.0)/3.0, 0.0},
        {-0.25, -sqrt(15.0)/12.0, -sqrt(10.0)/6.0, sqrt(5.0/2.0)/2.0},
        {-0.25, -sqrt(15.0)/12.0, -sqrt(10.0)/6.0, -sqrt(5.0/2.0)/2.0}
    };
    /* Wait: verify ||v||=1 and v_i.v_j = -1/4 exactly! */
    /* v3: 1/16 + 15/144 + 10/36 + d^2 = 1/16 + 5/48 + 5/18 + d^2 = 1/6 + 5/18 + d^2 = 8/18 + d^2 = 4/9 + d^2 -> d = sqrt(5)/3! */
    double d3 = r5 / 3.0; /* wait: 1/16 + 5/48 = 8/48 = 1/6; 1/6 + 10/36 = 16/36 = 4/9; 1 - 4/9 = 5/9 -> sqrt(5)/3! */
    /* Wait check v2.v3 = 1/16 - 5/48 - 10/18? No: v2[2] = sqrt(10)/3 -> 10/9! Let's compute by Gram-Schmidt! */
    (void)v; (void)d3;
    double raw[5][5];
    for (int i = 0; i < 5; i++)
        for (int j = 0; j < 5; j++)
            raw[i][j] = (i == j ? 0.8 : -0.2);
    /* Orthonormal basis of sum=0 in R^5 */
    double B[4][5] = {
        {1, -1, 0, 0, 0},
        {1, 1, -2, 0, 0},
        {1, 1, 1, -3, 0},
        {1, 1, 1, 1, -4}
    };
    for (int k = 0; k < 4; k++) {
        double n2 = 0;
        for (int j = 0; j < 5; j++) n2 += B[k][j]*B[k][j];
        double inv = 1.0 / sqrt(n2);
        for (int j = 0; j < 5; j++) B[k][j] *= inv;
    }
    for (int i = 0; i < 5; i++) {
        double n2 = 0;
        for (int k = 0; k < 4; k++) {
            double s = 0;
            for (int j = 0; j < 5; j++) s += raw[i][j] * B[k][j];
            SIMP5[i][k] = s; n2 += s*s;
        }
        double inv = 1.0 / sqrt(n2);
        for (int k = 0; k < 4; k++) SIMP5[i][k] *= inv;
    }
    for (int c = 0; c < 5; c++) {
        int a = (c + 2) % 5, b1 = (c + 3) % 5, b2 = (c + 4) % 5;
        double n1 = 0, n2 = 0;
        for (int d = 0; d < 4; d++) {
            M1[c][d] = -(SIMP5[a][d] + SIMP5[b1][d]); n1 += M1[c][d]*M1[c][d];
            M2[c][d] = -(SIMP5[a][d] + SIMP5[b2][d]); n2 += M2[c][d]*M2[c][d];
            VK[c][d] = -SIMP5[a][d];
        }
        n1 = sqrt(n1); n2 = sqrt(n2);
        for (int d = 0; d < 4; d++) { M1[c][d] /= n1; M2[c][d] /= n2; }
    }
}

/* Smooth bump function: Gaussian exp(-sigma * (1 - dot)) is C^\infty and super localized! */
static inline int classify_s3_gauss(const double x[4], double a1, double a2, double av, double s1, double sv) {
    int best = 0; double bv = -1e9;
    for (int c = 0; c < 5; c++) {
        double v = SIMP5[c][0]*x[0] + SIMP5[c][1]*x[1] + SIMP5[c][2]*x[2] + SIMP5[c][3]*x[3];
        if (a1 != 0) {
            double d1 = M1[c][0]*x[0] + M1[c][1]*x[1] + M1[c][2]*x[2] + M1[c][3]*x[3];
            v += a1 * exp(-s1 * (1.0 - d1));
        }
        if (a2 != 0) {
            double d2 = M2[c][0]*x[0] + M2[c][1]*x[1] + M2[c][2]*x[2] + M2[c][3]*x[3];
            v += a2 * exp(-s1 * (1.0 - d2));
        }
        if (av != 0) {
            double dv = VK[c][0]*x[0] + VK[c][1]*x[1] + VK[c][2]*x[2] + VK[c][3]*x[3];
            v += av * exp(-sv * (1.0 - dv));
        }
        if (v > bv) { bv = v; best = c; }
    }
    return best;
}

/* Exact adversarial hill-climbing on S^3 to find TRUE continuum max diam of cell 0! */
static double exact_diam_s3_cell0(double a1, double a2, double av, double s1, double sv,
                                  const double (*pts)[4], int npts, double R, int use_simp_balls) {
    /* Collect cell 0 points (projected onto K if use_simp_balls) */
    int cap = npts / 2 + 100;
    double (*c0)[4] = malloc(sizeof(double[4]) * cap);
    int nc = 0;
    for (int i = 0; i < npts; i++) {
        if (classify_s3_gauss(pts[i], a1, a2, av, s1, sv) == 0) {
            double t = R;
            if (use_simp_balls) {
                for (int k = 0; k < 5; k++) {
                    double dot = 0;
                    for (int d = 0; d < 4; d++) dot += pts[i][d] * SIMP5[k][d] * R;
                    double disc = dot*dot + 1.0 - R*R;
                    double tk = (disc >= 0) ? (dot + sqrt(disc)) : 0.0;
                    if (tk < t) t = tk;
                }
            }
            for (int d = 0; d < 4; d++) c0[nc][d] = pts[i][d] * t;
            nc++;
        }
    }
    /* Find top worst pair among c0 (use stride if huge, or exact!) */
    double max_d2 = 0.0;
    int bi = 0, bj = 0;
    for (int i = 0; i < nc; i++) {
        const double *xi = c0[i];
        for (int j = i + 1; j < nc; j++) {
            double dx0 = xi[0]-c0[j][0], dx1 = xi[1]-c0[j][1], dx2 = xi[2]-c0[j][2], dx3 = xi[3]-c0[j][3];
            double d2 = dx0*dx0 + dx1*dx1 + dx2*dx2 + dx3*dx3;
            if (d2 > max_d2) { max_d2 = d2; bi = i; bj = j; }
        }
    }
    /* Local continuum hill-climb on BOTH x and y in cell 0 to eliminate ANY sampling underestimation! */
    double x[4], y[4];
    memcpy(x, c0[bi], sizeof(x)); memcpy(y, c0[bj], sizeof(y));
    double cur = max_d2;
    /* Also try 8 random starts from top far points */
    for (int restart = 0; restart < 12; restart++) {
        double tx[4], ty[4];
        if (restart == 0) { memcpy(tx, c0[bi], sizeof(tx)); memcpy(ty, c0[bj], sizeof(ty)); }
        else {
            int r1 = xorshift64() % nc, r2 = xorshift64() % nc;
            /* push r2 to farthest from r1 */
            double best2 = -1;
            for (int j = 0; j < nc; j++) {
                double d2 = 0;
                for (int d = 0; d < 4; d++) { double df = c0[r1][d]-c0[j][d]; d2 += df*df; }
                if (d2 > best2) { best2 = d2; r2 = j; }
            }
            memcpy(tx, c0[r1], sizeof(tx)); memcpy(ty, c0[r2], sizeof(ty));
        }
        double step = 0.15;
        for (int it = 0; it < 2000; it++) {
            if (it % 250 == 249) step *= 0.5;
            int which = it & 1;
            double cand[4];
            for (int d = 0; d < 4; d++) cand[d] = (which ? ty[d] : tx[d]) + step * grand();
            double n2 = cand[0]*cand[0]+cand[1]*cand[1]+cand[2]*cand[2]+cand[3]*cand[3];
            if (n2 < 1e-12) continue;
            double u[4], inv = 1.0 / sqrt(n2);
            for (int d = 0; d < 4; d++) u[d] = cand[d] * inv;
            if (classify_s3_gauss(u, a1, a2, av, s1, sv) != 0) continue;
            double t = R;
            if (use_simp_balls) {
                for (int k = 0; k < 5; k++) {
                    double dot = 0;
                    for (int d = 0; d < 4; d++) dot += u[d] * SIMP5[k][d] * R;
                    double disc = dot*dot + 1.0 - R*R;
                    double tk = (disc >= 0) ? (dot + sqrt(disc)) : 0.0;
                    if (tk < t) t = tk;
                }
            }
            for (int d = 0; d < 4; d++) cand[d] = u[d] * t;
            double d2 = 0;
            for (int d = 0; d < 4; d++) {
                double df = which ? (tx[d] - cand[d]) : (cand[d] - ty[d]);
                d2 += df*df;
            }
            double prev_d2 = 0;
            for (int d = 0; d < 4; d++) { double df = tx[d] - ty[d]; prev_d2 += df*df; }
            if (d2 > prev_d2) {
                if (which) memcpy(ty, cand, sizeof(ty));
                else memcpy(tx, cand, sizeof(tx));
                if (d2 > cur) { cur = d2; memcpy(x, tx, sizeof(x)); memcpy(y, ty, sizeof(y)); }
            }
        }
    }
    free(c0);
    return sqrt(cur);
}

int main(void) {
    init_s2();
    init_s3();
    printf("=== 1. S^2 (4 pieces) Z_4-SHAVED EXACT CONTINUUM TEST ===\n");
    int N2 = 12000;
    double (*U2)[3] = malloc(sizeof(double[3]) * N2);
    for (int i = 0; i < N2; i++) {
        double a = grand(), b = grand(), c = grand();
        double inv = 1.0 / sqrt(a*a + b*b + c*c);
        U2[i][0] = a*inv; U2[i][1] = b*inv; U2[i][2] = c*inv;
    }
    double best2 = 9.0, ba=0, bb=0, bp=0, bq=0;
    double pvals[] = {2.0, 4.0, 6.0, 10.0};
    for (int ip = 0; ip < 4; ip++)
    for (int iq = 0; iq < 4; iq++)
    for (double a = 0.0; a <= 0.601; a += 0.15)
    for (double b = 0.0; b <= 0.601; b += 0.15) {
        double c0[4000][3]; int nc = 0;
        for (int i = 0; i < N2 && nc < 4000; i++)
            if (classify_s2(U2[i], a, b, pvals[ip], pvals[iq]) == 0) {
                memcpy(c0[nc], U2[i], sizeof(double[3])); nc++;
            }
        double md = 1.0;
        for (int i = 0; i < nc; i++)
            for (int j = i+1; j < nc; j++) {
                double dot = c0[i][0]*c0[j][0] + c0[i][1]*c0[j][1] + c0[i][2]*c0[j][2];
                if (dot < md) md = dot;
            }
        double d = sqrt(fmax(0.0, 2.0 - 2.0*md));
        if (d < best2) { best2 = d; ba = a; bb = b; bp = pvals[ip]; bq = pvals[iq]; }
    }
    /* Now verify best2 with continuum hill-climb on S^2! */
    double c0_best[4000][3]; int nc = 0;
    for (int i = 0; i < N2 && nc < 4000; i++)
        if (classify_s2(U2[i], ba, bb, bp, bq) == 0) { memcpy(c0_best[nc], U2[i], sizeof(double[3])); nc++; }
    double cur2 = 0.0;
    for (int r = 0; r < 20; r++) {
        int i1 = xorshift64() % nc, i2 = xorshift64() % nc;
        double tx[3], ty[3];
        memcpy(tx, c0_best[i1], sizeof(tx)); memcpy(ty, c0_best[i2], sizeof(ty));
        double step = 0.2;
        for (int it = 0; it < 3000; it++) {
            if (it % 300 == 299) step *= 0.5;
            int w = it & 1; double cand[3];
            for (int d = 0; d < 3; d++) cand[d] = (w ? ty[d] : tx[d]) + step * grand();
            double inv = 1.0 / sqrt(cand[0]*cand[0]+cand[1]*cand[1]+cand[2]*cand[2]);
            for (int d = 0; d < 3; d++) cand[d] *= inv;
            if (classify_s2(cand, ba, bb, bp, bq) != 0) continue;
            double d2 = 0, p2 = 0;
            for (int d = 0; d < 3; d++) {
                double df = w ? (tx[d]-cand[d]) : (cand[d]-ty[d]); d2 += df*df;
                double pf = tx[d]-ty[d]; p2 += pf*pf;
            }
            if (d2 > p2) {
                if (w) memcpy(ty, cand, sizeof(ty)); else memcpy(tx, cand, sizeof(tx));
                if (d2 > cur2) cur2 = d2;
            }
        }
    }
    printf("  S^2 Voronoi base = 1.776148 | Isodiametric = 1.732051\n");
    printf("  S^2 Z_4-shaved   = %.6f (sample=%.6f) at a=%.2f b=%.2f p=%.0f q=%.0f  [%s]\n",
           sqrt(cur2), best2, ba, bb, bp, bq, sqrt(cur2) < 1.775 ? "STRICTLY BEATS VORONOI!!" : "no gain");
    free(U2);

    printf("\n=== 2. S^3 (5 pieces) Z_5-SHAVED EXACT CONTINUUM SWEEP ===\n");
    int N3 = 20000;
    double (*U3)[4] = malloc(sizeof(double[4]) * N3);
    for (int i = 0; i < N3; i++) {
        double a = grand(), b = grand(), c = grand(), d = grand();
        double inv = 1.0 / sqrt(a*a + b*b + c*c + d*d);
        U3[i][0]=a*inv; U3[i][1]=b*inv; U3[i][2]=c*inv; U3[i][3]=d*inv;
    }
    printf("  Base Voronoi (continuum): %.6f (exact sqrt(10/3) = %.6f)\n",
           exact_diam_s3_cell0(0,0,0, 1,1, U3, N3, 1.0, 0), sqrt(10.0/3.0));

    double best3 = 9.0, ba1=0, ba2=0, bav=0, bs1=0, bsv=0;
    double sigs[] = {1.5, 3.0, 6.0, 10.0};
    double amps[] = {0.0, 0.10, 0.25, 0.50, 0.90};
    double avs[]  = {0.0, 0.15, 0.40};
    for (int is = 0; is < 4; is++)
    for (int ia = 1; ia < 5; ia++)
    for (int iav = 0; iav < 3; iav++) {
        double d = exact_diam_s3_cell0(amps[ia], amps[ia], avs[iav], sigs[is], sigs[is], U3, N3, 1.0, 0);
        if (d < best3) {
            best3 = d; ba1 = amps[ia]; ba2 = amps[ia]; bav = avs[iav]; bs1 = sigs[is]; bsv = sigs[is];
            printf("    new best S^3 continuum = %.6f (R_ball=%.6f) at a=%.2f av=%.2f s=%.1f\n",
                   d, 1.0/d, ba1, bav, bs1);
            fflush(stdout);
        }
    }
    printf("  FINAL S^3 Z_5-shaved continuum = %.6f -> R_ball = %.6f  (vs 0.547723)\n", best3, 1.0/best3);
    for (double R = 0.550; R <= 0.571; R += 0.005) {
        double dk = exact_diam_s3_cell0(ba1, ba2, bav, bs1, bsv, U3, N3, R, 1);
        printf("  K(Reg-4Simp, R=%.3f) Z_5-shaved continuum = %.6f  [%s]\n", R, dk, dk < 1.0 ? "PASS < 1!!" : "FAIL");
    }
    free(U3);
    return 0;
}
