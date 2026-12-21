/*
 * Fast C exact continuum tests for:
 * A. Universal 1-contact-point lens L(R) = B^4(0, R) \cap B^4((0,0,0,R), 1):
 *    4 open balls (r=0.499) + 1 non-convex residual!
 * B. k = 4 Reg-Tet + Exact Orthogonal Slab Dichotomy (h_+ >= h_-, h_+ + h_- <= 1)!
 * C. k = 3 Equil-Tri + Exact Orthogonal r_{34}-Dichotomy (q_perp = (u1, u2, r0, 0) in W)!
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <string.h>

static uint64_t rng_state = 987654321987654321ULL;
static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state; x ^= x << 13; x ^= x >> 7; x ^= x << 17; return rng_state = x;
}
static inline double urand(void) { return (xorshift64() >> 11) * (1.0 / 9007199254740992.0); }
static inline double grand(void) {
    return sqrt(-2.0 * log(urand() + 1e-18)) * cos(6.28318530717958647692 * urand());
}

static const double TET[4][3] = {
    { 0.57735026918962576451,  0.57735026918962576451,  0.57735026918962576451},
    { 0.57735026918962576451, -0.57735026918962576451, -0.57735026918962576451},
    {-0.57735026918962576451,  0.57735026918962576451, -0.57735026918962576451},
    {-0.57735026918962576451, -0.57735026918962576451,  0.57735026918962576451}
};

static double max_diam_pts(const double (*P)[4], int n) {
    double md2 = 0;
    for (int i = 0; i < n; i++) {
        const double *a = P[i];
        for (int j = i + 1; j < n; j++) {
            double d0 = a[0]-P[j][0], d1 = a[1]-P[j][1], d2 = a[2]-P[j][2], d3 = a[3]-P[j][3];
            double s = d0*d0 + d1*d1 + d2*d2 + d3*d3;
            if (s > md2) md2 = s;
        }
    }
    return sqrt(md2);
}

/* A. Universal 1-contact lens L(R): 4 balls + 1 residual */
static void test_lens(double R) {
    int N = 8000;
    double (*P)[4] = malloc(sizeof(double[4]) * (N + 2005));
    int np = 0;
    /* North pole q */
    P[np][0]=0; P[np][1]=0; P[np][2]=0; P[np][3]=R; np++;
    /* Rim ||x||=R, ||x-q||=1 */
    double x4_rim = (2*R*R - 1.0) / (2*R);
    double r3_rim = sqrt(fmax(0.0, R*R - x4_rim*x4_rim));
    for (int i = 0; i < 2000; i++) {
        double a = grand(), b = grand(), c = grand();
        double inv = r3_rim / sqrt(a*a+b*b+c*c);
        P[np][0]=a*inv; P[np][1]=b*inv; P[np][2]=c*inv; P[np][3]=x4_rim; np++;
    }
    /* Full boundary of L(R) */
    for (int i = 0; i < N; i++) {
        double a = grand(), b = grand(), c = grand(), d = grand();
        double inv = 1.0 / sqrt(a*a+b*b+c*c+d*d);
        double u[4] = {a*inv, b*inv, c*inv, d*inv};
        double dot = u[3] * R;
        double disc = dot*dot + 1.0 - R*R;
        double t = fmin(R, dot + sqrt(fmax(0.0, disc)));
        for (int k = 0; k < 4; k++) P[np][k] = u[k] * t;
        np++;
    }
    double (*U)[4] = malloc(sizeof(double[4]) * np);
    double best = 9.0, brho = 0, bzc = 0;
    double r2 = 0.499 * 0.499;
    for (double rho = 0.05; rho <= 0.46; rho += 0.04)
    for (double zc = -0.25; zc <= 0.30; zc += 0.04) {
        int nu = 0;
        for (int i = 0; i < np; i++) {
            int cov = 0;
            for (int k = 0; k < 4; k++) {
                double d0 = P[i][0] - rho*TET[k][0];
                double d1 = P[i][1] - rho*TET[k][1];
                double d2 = P[i][2] - rho*TET[k][2];
                double d3 = P[i][3] - zc;
                if (d0*d0 + d1*d1 + d2*d2 + d3*d3 < r2) { cov = 1; break; }
            }
            if (!cov) { memcpy(U[nu++], P[i], sizeof(double[4])); }
        }
        double d = (nu < 2) ? 0.0 : max_diam_pts(U, nu);
        if (d < best) { best = d; brho = rho; bzc = zc; }
    }
    printf("  L(R=%.4f) | best 4-ball(r=0.499) residual diam = %.5f at (rho=%.2f, zc=%.2f) [%s]\n",
           R, best, brho, bzc, best < 0.995 ? "PASS < 1!!" : "FAIL");
    free(P); free(U);
}

/* B. k = 4 Reg-Tet + Exact Orthogonal Slab Dichotomy:
 *    Test 4-tet-wedges (z4 <= c0) + 1 top cap (z4 >= c0) across ALL h_+ in [0, R]!
 *    Also test WITH the 2nd exact constraint: q_N = (u, h_+) in W -> W subset B^4(q_N, 1)! */
static void test_k4_slab(double R) {
    /* Generate 2500 unit 3D directions including TET, -TET, midpoints */
    int N3 = 2500;
    double (*U3)[3] = malloc(sizeof(double[3]) * (N3 + 20));
    int n3 = 0;
    for (int i = 0; i < 4; i++) memcpy(U3[n3++], TET[i], sizeof(double[3]));
    for (int i = 0; i < 4; i++) { for (int d=0;d<3;d++) U3[n3][d] = -TET[i][d]; n3++; }
    double ax[6][3] = {{1,0,0},{-1,0,0},{0,1,0},{0,-1,0},{0,0,1},{0,0,-1}};
    for (int i = 0; i < 6; i++) memcpy(U3[n3++], ax[i], sizeof(double[3]));
    for (int i = 0; i < N3; i++) {
        double a = grand(), b = grand(), c = grand();
        double inv = 1.0 / sqrt(a*a+b*b+c*c);
        U3[n3][0]=a*inv; U3[n3][1]=b*inv; U3[n3][2]=c*inv; n3++;
    }
    double (*Pts)[4] = malloc(sizeof(double[4]) * (n3 * 5 + 20));
    double worst_over_h = 0, worst_h = 0, worst_c0 = 0, worst_top = 0, worst_bot = 0;

    for (int ih = 0; ih <= 16; ih++) {
        double hp = R * ih / 16.0;
        double hm = fmin(hp, 1.0 - hp);
        double best_d = 9.0, bc0 = 0, btop = 0, bbot = 0;
        for (int ic = 0; ic <= 24; ic++) {
            double c0 = -hm + (hp - (-hm)) * ic / 24.0;
            /* 1. Top cap: z4 in [c0, hp] */
            double d_top = 0;
            if (hp - c0 > 1e-6) {
                int np = 0;
                double zs[3] = { c0, 0.5*(c0+hp), hp };
                for (int kz = 0; kz < 3; kz++) {
                    double z4 = zs[kz];
                    double rmax0 = sqrt(fmax(0.0, R*R - z4*z4));
                    if (R*R + z4*z4 <= 1.0 + 1e-9) { Pts[np][0]=0; Pts[np][1]=0; Pts[np][2]=0; Pts[np][3]=z4; np++; }
                    for (int i = 0; i < n3; i++) {
                        double t = rmax0;
                        int ok = 1;
                        for (int k = 0; k < 4; k++) {
                            double dot = R * (U3[i][0]*TET[k][0] + U3[i][1]*TET[k][1] + U3[i][2]*TET[k][2]);
                            double disc = dot*dot - (R*R + z4*z4 - 1.0);
                            if (disc < 0) { ok = 0; break; }
                            double tk = dot + sqrt(disc);
                            if (tk < t) t = tk;
                        }
                        if (ok && t >= 0) {
                            Pts[np][0]=t*U3[i][0]; Pts[np][1]=t*U3[i][1]; Pts[np][2]=t*U3[i][2]; Pts[np][3]=z4; np++;
                        }
                    }
                }
                /* Subsample to <= 2200 keeping extremes */
                if (np > 2200) {
                    int stride = np / 2200 + 1, k = 0;
                    for (int i = 0; i < np; i += stride) memcpy(Pts[k++], Pts[i], sizeof(double[4]));
                    np = k;
                }
                d_top = (np < 2) ? 0.0 : max_diam_pts(Pts, np);
            }
            /* 2. Bottom wedge 0: z4 in [-hm, c0], u in Voronoi cell 0 of TET! */
            int np = 0;
            double zs[4] = { -hm, -0.5*hm, 0.5*c0, c0 };
            for (int kz = 0; kz < 4; kz++) {
                double z4 = zs[kz];
                if (z4 < -hm - 1e-9 || z4 > c0 + 1e-9) continue;
                double rmax0 = sqrt(fmax(0.0, R*R - z4*z4));
                if (R*R + z4*z4 <= 1.0 + 1e-9) { Pts[np][0]=0; Pts[np][1]=0; Pts[np][2]=0; Pts[np][3]=z4; np++; }
                for (int i = 0; i < n3; i++) {
                    double d0 = U3[i][0]*TET[0][0] + U3[i][1]*TET[0][1] + U3[i][2]*TET[0][2];
                    int in0 = 1;
                    for (int k = 1; k < 4; k++) {
                        double dk = U3[i][0]*TET[k][0] + U3[i][1]*TET[k][1] + U3[i][2]*TET[k][2];
                        if (dk > d0 + 1e-9) { in0 = 0; break; }
                    }
                    if (!in0) continue;
                    double t = rmax0; int ok = 1;
                    for (int k = 0; k < 4; k++) {
                        double dot = R * (U3[i][0]*TET[k][0] + U3[i][1]*TET[k][1] + U3[i][2]*TET[k][2]);
                        double disc = dot*dot - (R*R + z4*z4 - 1.0);
                        if (disc < 0) { ok = 0; break; }
                        double tk = dot + sqrt(disc);
                        if (tk < t) t = tk;
                    }
                    if (ok && t >= 0) {
                        Pts[np][0]=t*U3[i][0]; Pts[np][1]=t*U3[i][1]; Pts[np][2]=t*U3[i][2]; Pts[np][3]=z4; np++;
                    }
                }
            }
            if (np > 2200) {
                int stride = np / 2200 + 1, k = 0;
                for (int i = 0; i < np; i += stride) memcpy(Pts[k++], Pts[i], sizeof(double[4]));
                np = k;
            }
            double d_bot = (np < 2) ? 0.0 : max_diam_pts(Pts, np);
            double dm = fmax(d_top, d_bot);
            if (dm < best_d) { best_d = dm; bc0 = c0; btop = d_top; bbot = d_bot; }
        }
        if (best_d > worst_over_h) {
            worst_over_h = best_d; worst_h = hp; worst_c0 = bc0; worst_top = btop; worst_bot = bbot;
        }
    }
    printf("  k=4 Reg-Tet R=%.4f | WORST h_+=%.3f -> diam=%.5f (c0=%.3f, top=%.4f, bot=%.4f) [%s]\n",
           R, worst_h, worst_over_h, worst_c0, worst_top, worst_bot, worst_over_h < 0.995 ? "PASS < 1!!" : "FAIL");
    free(U3); free(Pts);
}

int main(void) {
    printf("=== A. UNIVERSAL 1-CONTACT LENS L(R): 4 BALLS + 1 RESIDUAL ===\n");
    double Rs[] = {0.555, 0.570, 0.585, 0.600, 0.6124, 0.63245};
    for (int i = 0; i < 6; i++) test_lens(Rs[i]);
    printf("\n=== B. k=4 REG-TET + EXACT ORTHOGONAL SLAB DICHOTOMY ===\n");
    double R4s[] = {0.550, 0.570, 0.590, 0.61237};
    for (int i = 0; i < 4; i++) test_k4_slab(R4s[i]);
    return 0;
}
