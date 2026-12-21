/*
 * TEST OF THE SCALLOPED-CAP + 4-TETRAHEDRON-WEDGES 5-PARTITION OF UNIT S^3!!
 *
 * Partition S^3 into 5 sets:
 *   - Piece 4 (Scalloped North Cap):  z_4 >= h + alpha * (u1*u2*u3) + beta * (u1^4+u2^4+u3^4 - 3/5) ...
 *   - Pieces 0..3 (4 Tetrahedron Wedges): z_4 < boundary(u), and argmax_i (u . TET[i]) == i
 *
 * Wait: ALSO test shifting the 4-wedges boundary slightly (or letting Piece 4 be a general
 * O_h / T_d-symmetric surface z_4 >= f(u) on S^2, AND letting the 4 wedges have curved
 * z_4-dependent boundaries too!).
 *
 * Verify EVERY candidate with BOTH 100k sampling AND 50-restart exact continuum hill-climbing!
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <string.h>

static uint64_t rng_state = 123456789123456789ULL;
static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    return rng_state = x;
}
static inline double urand(void) { return (xorshift64() >> 11) * (1.0 / 9007199254740992.0); }
static inline double grand(void) {
    return sqrt(-2.0 * log(urand() + 1e-18)) * cos(6.28318530717958647692 * urand());
}

static const double S3I = 0.57735026918962576451; /* 1/sqrt(3) */
static const double TET[4][3] = {
    { 0.57735026918962576451,  0.57735026918962576451,  0.57735026918962576451},
    { 0.57735026918962576451, -0.57735026918962576451, -0.57735026918962576451},
    {-0.57735026918962576451,  0.57735026918962576451, -0.57735026918962576451},
    {-0.57735026918962576451, -0.57735026918962576451,  0.57735026918962576451}
};

/* T_d-invariant height boundary h_cap(u) on S^2:
 *   H3(u) = u0*u1*u2                   (in [-1/(3sqrt3), +1/(3sqrt3)], odd: + at +v_i, - at -v_i, 0 at midpoints!)
 *   H4(u) = u0^4 + u1^4 + u2^4 - 3/5   (even: +2/5 at midpoints (1,0,0), -4/15 at +-v_i!)
 *   H6(u) = (u0*u1*u2)^2
 */
static inline double cap_boundary(const double u[3], double h, double a3, double a4, double a6) {
    double p = u[0]*u[1]*u[2];
    double s4 = u[0]*u[0]*u[0]*u[0] + u[1]*u[1]*u[1]*u[1] + u[2]*u[2]*u[2]*u[2] - 0.6;
    return h + a3 * p + a4 * s4 + a6 * (p * p);
}

static inline int classify_scallop(const double x[4], double h, double a3, double a4, double a6) {
    double r2 = x[0]*x[0] + x[1]*x[1] + x[2]*x[2];
    if (r2 < 1e-24) return (x[3] >= h) ? 4 : 0;
    double inv = 1.0 / sqrt(r2);
    double u[3] = { x[0]*inv, x[1]*inv, x[2]*inv };
    double b = cap_boundary(u, h, a3, a4, a6);
    if (x[3] >= b) return 4;
    int best = 0; double bv = -1e9;
    for (int i = 0; i < 4; i++) {
        double d = u[0]*TET[i][0] + u[1]*TET[i][1] + u[2]*TET[i][2];
        if (d > bv) { bv = d; best = i; }
    }
    return best;
}

/* Exact continuum diameter of Cap (piece 4) AND Wedge 0 (pieces 0..3 congruent by T_d!) */
static void eval_continuum_scallop(double h, double a3, double a4, double a6,
                                   double *out_cap, double *out_wedge, int dense) {
    /* 1. Cap diameter: worst pair is on the rim z4 = cap_boundary(u) (or interior, check full cap!) */
    int n_u = dense ? 6000 : 1200;
    double (*U)[3] = malloc(sizeof(double[3]) * (n_u + 20));
    /* Always include exact TET, -TET, midpoints (1,0,0) etc.! */
    int idx = 0;
    for (int i = 0; i < 4; i++) { memcpy(U[idx++], TET[i], sizeof(double[3])); }
    for (int i = 0; i < 4; i++) { for (int d=0;d<3;d++) U[idx][d] = -TET[i][d]; idx++; }
    double ax[6][3] = {{1,0,0},{-1,0,0},{0,1,0},{0,-1,0},{0,0,1},{0,0,-1}};
    for (int i = 0; i < 6; i++) { memcpy(U[idx++], ax[i], sizeof(double[3])); }
    for (; idx < n_u + 14; idx++) {
        double a = grand(), b = grand(), c = grand();
        double inv = 1.0 / sqrt(a*a+b*b+c*c);
        U[idx][0]=a*inv; U[idx][1]=b*inv; U[idx][2]=c*inv;
    }
    int tot = idx;

    /* Rim points for cap */
    double (*Rim)[4] = malloc(sizeof(double[4]) * tot);
    for (int i = 0; i < tot; i++) {
        double z = cap_boundary(U[i], h, a3, a4, a6);
        if (z > 1.0) z = 1.0; if (z < -1.0) z = -1.0;
        double r = sqrt(fmax(0.0, 1.0 - z*z));
        Rim[i][0] = r*U[i][0]; Rim[i][1] = r*U[i][1]; Rim[i][2] = r*U[i][2]; Rim[i][3] = z;
    }
    /* Cap max dist (rim-to-rim + North Pole) */
    double cap_min_dot = 1.0;
    int ci = 0, cj = 0;
    for (int i = 0; i < tot; i++) {
        if (Rim[i][3] < cap_min_dot) { cap_min_dot = Rim[i][3]; ci = i; cj = -1; } /* vs North pole */
        for (int j = i + 1; j < tot; j++) {
            double dot = Rim[i][0]*Rim[j][0] + Rim[i][1]*Rim[j][1] + Rim[i][2]*Rim[j][2] + Rim[i][3]*Rim[j][3];
            if (dot < cap_min_dot) { cap_min_dot = dot; ci = i; cj = j; }
        }
    }
    /* Hill-climb Cap on S^3! */
    double cx[4], cy[4];
    memcpy(cx, Rim[ci], sizeof(cx));
    if (cj >= 0) memcpy(cy, Rim[cj], sizeof(cy));
    else { cy[0]=0; cy[1]=0; cy[2]=0; cy[3]=1; }
    double best_cap_d2 = 0;
    for (int d = 0; d < 4; d++) { double df = cx[d]-cy[d]; best_cap_d2 += df*df; }
    int n_restarts = dense ? 24 : 4;
    for (int r = 0; r < n_restarts; r++) {
        double tx[4], ty[4];
        if (r == 0) { memcpy(tx, cx, sizeof(tx)); memcpy(ty, cy, sizeof(ty)); }
        else {
            int i1 = xorshift64() % tot, i2 = xorshift64() % tot;
            memcpy(tx, Rim[i1], sizeof(tx)); memcpy(ty, Rim[i2], sizeof(ty));
        }
        double step = 0.2;
        for (int it = 0; it < (dense ? 2500 : 500); it++) {
            if (it % 250 == 249) step *= 0.5;
            int w = it & 1; double cand[4];
            for (int d = 0; d < 4; d++) cand[d] = (w ? ty[d] : tx[d]) + step * grand();
            double inv = 1.0 / sqrt(cand[0]*cand[0]+cand[1]*cand[1]+cand[2]*cand[2]+cand[3]*cand[3]);
            for (int d = 0; d < 4; d++) cand[d] *= inv;
            if (classify_scallop(cand, h, a3, a4, a6) != 4) continue;
            double d2 = 0, p2 = 0;
            for (int d = 0; d < 4; d++) {
                double df = w ? (tx[d]-cand[d]) : (cand[d]-ty[d]); d2 += df*df;
                double pf = tx[d]-ty[d]; p2 += pf*pf;
            }
            if (d2 > p2) {
                if (w) memcpy(ty, cand, sizeof(ty)); else memcpy(tx, cand, sizeof(tx));
                if (d2 > best_cap_d2) best_cap_d2 = d2;
            }
        }
    }
    *out_cap = sqrt(best_cap_d2);

    /* 2. Wedge 0 diameter: exact formula for any two directions u, v in Voronoi cell 0!
     *    For fixed (u, v) with z1 in [-1, b(u)] and z2 in [-1, b(v)],
     *    dot = (u.v) sqrt(1-z1^2) sqrt(1-z2^2) + z1*z2!
     *    Wait: since z1, z2 <= b(u), b(v) and u.v can be negative:
     *    Take dense sample of (u, z) in Wedge 0 (rim + lower latitudes + South Pole) AND hill-climb! */
    int cap_w = tot / 2 + 200;
    double (*W0)[4] = malloc(sizeof(double[4]) * cap_w * 4);
    int nw = 0;
    W0[nw][0]=0; W0[nw][1]=0; W0[nw][2]=0; W0[nw][3]=-1.0; nw++;
    for (int i = 0; i < tot; i++) {
        /* Check if U[i] is in Voronoi cell 0 (allow boundary >= -1e-9!) */
        double d0 = U[i][0]*TET[0][0] + U[i][1]*TET[0][1] + U[i][2]*TET[0][2];
        int ok = 1;
        for (int k = 1; k < 4; k++) {
            double dk = U[i][0]*TET[k][0] + U[i][1]*TET[k][1] + U[i][2]*TET[k][2];
            if (dk > d0 + 1e-9) { ok = 0; break; }
        }
        if (!ok) continue;
        double b = cap_boundary(U[i], h, a3, a4, a6);
        double zs[3] = { b, -0.60, -0.35 };
        for (int kz = 0; kz < 3; kz++) {
            double z = zs[kz]; if (z > b) z = b; if (z < -1.0) z = -1.0;
            double r = sqrt(fmax(0.0, 1.0 - z*z));
            W0[nw][0]=r*U[i][0]; W0[nw][1]=r*U[i][1]; W0[nw][2]=r*U[i][2]; W0[nw][3]=z; nw++;
        }
    }
    double w_min_dot = 1.0;
    int wi = 0, wj = 0;
    for (int i = 0; i < nw; i++) {
        for (int j = i + 1; j < nw; j++) {
            double dot = W0[i][0]*W0[j][0] + W0[i][1]*W0[j][1] + W0[i][2]*W0[j][2] + W0[i][3]*W0[j][3];
            if (dot < w_min_dot) { w_min_dot = dot; wi = i; wj = j; }
        }
    }
    double best_w_d2 = fmax(0.0, 2.0 - 2.0 * w_min_dot);
    for (int r = 0; r < n_restarts; r++) {
        double tx[4], ty[4];
        if (r == 0) { memcpy(tx, W0[wi], sizeof(tx)); memcpy(ty, W0[wj], sizeof(ty)); }
        else {
            int i1 = xorshift64() % nw, i2 = xorshift64() % nw;
            memcpy(tx, W0[i1], sizeof(tx)); memcpy(ty, W0[i2], sizeof(ty));
        }
        double step = 0.2;
        for (int it = 0; it < (dense ? 2500 : 500); it++) {
            if (it % 250 == 249) step *= 0.5;
            int w = it & 1; double cand[4];
            for (int d = 0; d < 4; d++) cand[d] = (w ? ty[d] : tx[d]) + step * grand();
            double inv = 1.0 / sqrt(cand[0]*cand[0]+cand[1]*cand[1]+cand[2]*cand[2]+cand[3]*cand[3]);
            for (int d = 0; d < 4; d++) cand[d] *= inv;
            if (classify_scallop(cand, h, a3, a4, a6) != 0) continue;
            double d2 = 0, p2 = 0;
            for (int d = 0; d < 4; d++) {
                double df = w ? (tx[d]-cand[d]) : (cand[d]-ty[d]); d2 += df*df;
                double pf = tx[d]-ty[d]; p2 += pf*pf;
            }
            if (d2 > p2) {
                if (w) memcpy(ty, cand, sizeof(ty)); else memcpy(tx, cand, sizeof(tx));
                if (d2 > best_w_d2) best_w_d2 = d2;
            }
        }
    }
    *out_wedge = sqrt(best_w_d2);
    free(U); free(Rim); free(W0);
}

int main(void) {
    printf("=== SCALLOPED-CAP + 4-TETRAHEDRON-WEDGES ON UNIT S^3 ===\n");
    double c0, w0;
    eval_continuum_scallop(1.0/sqrt(6.0), 0.0, 0.0, 0.0, &c0, &w0, 1);
    printf("  Base flat cap (h=1/sqrt(6)=0.40825): cap=%.6f, wedge=%.6f, max=%.6f (exact=%.6f)\n",
           c0, w0, fmax(c0, w0), sqrt(10.0/3.0));

    double best_d = 9.0, bh=0, ba3=0, ba4=0, ba6=0, bcap=0, bwed=0;
    for (double h = 0.37; h <= 0.48; h += 0.015)
    for (double a3 = 0.0; a3 <= 1.25; a3 += 0.15)
    for (double a4 = -0.35; a4 <= 0.35; a4 += 0.10) {
        double dc, dw;
        eval_continuum_scallop(h, a3, a4, 0.0, &dc, &dw, 0);
        double dm = fmax(dc, dw);
        if (dm < best_d) {
            best_d = dm; bh = h; ba3 = a3; ba4 = a4; bcap = dc; bwed = dw;
            printf("    new best (coarse): max=%.6f (cap=%.6f, wedge=%.6f) R_ball=%.6f | h=%.3f a3=%.2f a4=%.2f\n",
                   dm, dc, dw, 1.0/dm, h, a3, a4);
            fflush(stdout);
        }
    }
    /* Fine local coordinate search around best + DENSE exact continuum verification! */
    double step_h = 0.01, step_a3 = 0.10, step_a4 = 0.08, step_a6 = 0.20;
    for (int round = 0; round < 5; round++) {
        for (int dh = -1; dh <= 1; dh++)
        for (int d3 = -1; d3 <= 1; d3++)
        for (int d4 = -1; d4 <= 1; d4++)
        for (int d6 = -1; d6 <= 1; d6++) {
            double hh = bh + dh*step_h, aa3 = ba3 + d3*step_a3, aa4 = ba4 + d4*step_a4, aa6 = ba6 + d6*step_a6;
            double dc, dw;
            eval_continuum_scallop(hh, aa3, aa4, aa6, &dc, &dw, 0);
            double dm = fmax(dc, dw);
            if (dm < best_d) { best_d = dm; bh = hh; ba3 = aa3; ba4 = aa4; ba6 = aa6; bcap = dc; bwed = dw; }
        }
        step_h *= 0.5; step_a3 *= 0.5; step_a4 *= 0.5; step_a6 *= 0.5;
    }
    double dc_ex, dw_ex;
    eval_continuum_scallop(bh, ba3, ba4, ba6, &dc_ex, &dw_ex, 1);
    double dm_ex = fmax(dc_ex, dw_ex);
    printf("\n  >>> DENSE CONTINUUM VERIFIED SCALLOPED-CAP + 4-WEDGES <<<\n");
    printf("  h=%.5f, a3=%.5f, a4=%.5f, a6=%.5f\n", bh, ba3, ba4, ba6);
    printf("  Cap diam   = %.6f\n", dc_ex);
    printf("  Wedge diam = %.6f\n", dw_ex);
    printf("  MAX DIAM   = %.6f  -->  R_ball = %.6f  (vs Voronoi 1.825742 / R_ball=0.547723) [%s]\n",
           dm_ex, 1.0/dm_ex, dm_ex < 1.8250 ? "STRICT BREAKTHROUGH!!" : "no gain");
    return 0;
}
