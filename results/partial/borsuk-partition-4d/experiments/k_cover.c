#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

#define MAX_PTS 4096
#define MAX_K 5

static uint64_t rng_state = 7777777771234567ULL;
static inline uint64_t xrand(void) {
    uint64_t x = rng_state;
    x ^= x >> 12; x ^= x << 25; x ^= x >> 27;
    rng_state = x;
    return x * 2685821657736338717ULL;
}
static inline double urand(void) { return (double)(xrand() >> 11) * (1.0 / 9007199254740992.0); }
static double grand(void) {
    return sqrt(-2.0 * log(urand() + 1e-15)) * cos(6.283185307179586 * urand());
}

static double g_pts[MAX_PTS][4];
static float g_D[MAX_PTS][MAX_PTS];
static int g_npts;

static void sample_K(double R, int k, const double P[MAX_K][4], int n_rand) {
    g_npts = 0;
    double dirs[MAX_PTS][4];
    int nd = 0;
    for (int i = 0; i < k; i++) {
        double nm = sqrt(P[i][0]*P[i][0] + P[i][1]*P[i][1] + P[i][2]*P[i][2] + P[i][3]*P[i][3]);
        for (int s = -1; s <= 1; s += 2) {
            for (int d = 0; d < 4; d++) dirs[nd][d] = s * P[i][d] / nm;
            nd++;
        }
    }
    int in_r2 = 1;
    for (int i = 0; i < k; i++) if (fabs(P[i][2]) > 1e-9 || fabs(P[i][3]) > 1e-9) in_r2 = 0;
    if (in_r2) {
        for (int t = 0; t < 120; t++) {
            double ang = 6.283185307179586 * t / 120.0;
            dirs[nd][0] = 0; dirs[nd][1] = 0; dirs[nd][2] = cos(ang); dirs[nd][3] = sin(ang);
            nd++;
        }
    }
    for (int r = 0; r < n_rand && nd < MAX_PTS; r++) {
        double nm = 0;
        for (int d = 0; d < 4; d++) { dirs[nd][d] = grand(); nm += dirs[nd][d] * dirs[nd][d]; }
        nm = sqrt(nm);
        for (int d = 0; d < 4; d++) dirs[nd][d] /= nm;
        nd++;
    }
    for (int m = 0; m < nd; m++) {
        double tmax = R;
        for (int i = 0; i < k; i++) {
            double dot = 0;
            for (int d = 0; d < 4; d++) dot += dirs[m][d] * P[i][d];
            double disc = dot * dot + 1.0 - R * R;
            double tb = dot + sqrt(disc > 0 ? disc : 0);
            if (tb < tmax) tmax = tb;
        }
        for (int d = 0; d < 4; d++) g_pts[m][d] = dirs[m][d] * tmax;
    }
    g_npts = nd;
    for (int i = 0; i < g_npts; i++) {
        g_D[i][i] = 0.0f;
        for (int j = i + 1; j < g_npts; j++) {
            double s = 0;
            for (int d = 0; d < 4; d++) { double df = g_pts[i][d] - g_pts[j][d]; s += df * df; }
            float dist = (float)sqrt(s);
            g_D[i][j] = g_D[j][i] = dist;
        }
    }
}

static float eval_power5(const double C[5][4], const double W[5]) {
    int idx[5][MAX_PTS];
    int cnt[5] = {0};
    double c2[5];
    for (int c = 0; c < 5; c++)
        c2[c] = C[c][0]*C[c][0] + C[c][1]*C[c][1] + C[c][2]*C[c][2] + C[c][3]*C[c][3] - W[c];

    for (int i = 0; i < g_npts; i++) {
        int best = 0;
        double best_sc = -1e18;
        const double *p = g_pts[i];
        for (int c = 0; c < 5; c++) {
            double sc = 2.0 * (p[0]*C[c][0] + p[1]*C[c][1] + p[2]*C[c][2] + p[3]*C[c][3]) - c2[c];
            if (sc > best_sc) { best_sc = sc; best = c; }
        }
        idx[best][cnt[best]++] = i;
    }
    float max_d = 0.0f;
    for (int c = 0; c < 5; c++) {
        int nc = cnt[c];
        const int *arr = idx[c];
        for (int a = 0; a < nc; a++) {
            const float *row = g_D[arr[a]];
            for (int b = a + 1; b < nc; b++) {
                float d = row[arr[b]];
                if (d > max_d) max_d = d;
            }
        }
    }
    return max_d;
}

static double optimize_power5(int restarts, int iters, double best_C[5][4], double best_W[5]) {
    double glob_best = 10.0;
    double C[5][4], W[5], nC[5][4], nW[5];
    for (int r = 0; r < restarts; r++) {
        for (int c = 0; c < 5; c++) {
            for (int d = 0; d < 4; d++) C[c][d] = 0.4 * grand();
            W[c] = 0.0;
        }
        double cur = eval_power5(C, W);
        double step = 0.20;
        for (int it = 0; it < iters; it++) {
            if (it == iters / 3) step = 0.07;
            if (it == 2 * iters / 3) step = 0.02;
            if (it == 5 * iters / 6) step = 0.006;
            memcpy(nC, C, sizeof(C));
            memcpy(nW, W, sizeof(W));
            int j = (int)(xrand() % 5);
            if ((xrand() % 5) < 4) {
                for (int d = 0; d < 4; d++) nC[j][d] += step * grand();
            } else {
                nW[j] += 0.3 * step * grand();
            }
            double nv = eval_power5(nC, nW);
            if (nv < cur) {
                memcpy(C, nC, sizeof(C));
                memcpy(W, nW, sizeof(W));
                cur = nv;
            }
        }
        if (cur < glob_best) {
            glob_best = cur;
            memcpy(best_C, C, sizeof(C));
            memcpy(best_W, W, sizeof(W));
        }
    }
    return glob_best;
}

static void test_config(const char *name, double R, int k, const double P[MAX_K][4]) {
    sample_K(R, k, P, 1800);
    float dK = 0.0f;
    for (int i = 0; i < g_npts; i++)
        for (int j = i + 1; j < g_npts; j++)
            if (g_D[i][j] > dK) dK = g_D[i][j];
    double bC[5][4], bW[5];
    double d5 = optimize_power5(18, 1200, bC, bW);
    sample_K(R, k, P, 3400);
    double d5_ver = eval_power5(bC, bW);
    printf("%-28s | diamK=%7.5f | opt5=%7.5f | ver5=%7.5f | %s\n",
           name, dK, d5, d5_ver, d5_ver < 0.999 ? "YES (<1)!!" : "NO (>=1)");
    fflush(stdout);
}

int main(void) {
    printf("=== ULTRA-FAST C 5-POWER-DIAGRAM COVER TEST OF K(p_1..p_k) ===\n");
    double tri[MAX_K][4] = {{0}};
    for (int i = 0; i < 3; i++) {
        tri[i][0] = cos(2.0 * M_PI * i / 3.0);
        tri[i][1] = sin(2.0 * M_PI * i / 3.0);
    }
    double Rs3[] = {0.550, 0.560, 0.570, 1.0 / sqrt(3.0)};
    for (int t = 0; t < 4; t++) {
        double P[MAX_K][4] = {{0}};
        for (int i = 0; i < 3; i++) for (int d = 0; d < 4; d++) P[i][d] = tri[i][d] * Rs3[t];
        char buf[64]; snprintf(buf, sizeof(buf), "k=3 Equil-Tri (R=%.4f)", Rs3[t]);
        test_config(buf, Rs3[t], 3, P);
    }
    double RsIso[] = {0.548, 0.555, 0.565, 0.572};
    for (int t = 0; t < 4; t++) {
        double R = RsIso[t];
        double sa = 1.0 / (2.0 * R), ca = sqrt(1.0 - sa * sa);
        double P[MAX_K][4] = {{ca*R, sa*R, 0, 0}, {ca*R, -sa*R, 0, 0}, {-R, 0, 0, 0}};
        char buf[64]; snprintf(buf, sizeof(buf), "k=3 MaxIsosc  (R=%.4f)", R);
        test_config(buf, R, 3, P);
    }
    double tet[MAX_K][4] = {{1,1,1,0},{1,-1,-1,0},{-1,1,-1,0},{-1,-1,1,0}};
    for (int i = 0; i < 4; i++) for (int d = 0; d < 4; d++) tet[i][d] /= sqrt(3.0);
    double Rs4[] = {0.550, 0.570, 0.590, sqrt(3.0/8.0)};
    for (int t = 0; t < 4; t++) {
        double P[MAX_K][4] = {{0}};
        for (int i = 0; i < 4; i++) for (int d = 0; d < 4; d++) P[i][d] = tet[i][d] * Rs4[t];
        char buf[64]; snprintf(buf, sizeof(buf), "k=4 Reg-Tet   (R=%.4f)", Rs4[t]);
        test_config(buf, Rs4[t], 4, P);
    }
    double RsD[] = {0.550, 0.570, 0.590};
    for (int t = 0; t < 3; t++) {
        double R = RsD[t];
        double a = sqrt(R * R - 0.25);
        double P[MAX_K][4] = {{0.5,0,a,0},{-0.5,0,a,0},{0,0.5,-a,0},{0,-0.5,-a,0}};
        char buf[64]; snprintf(buf, sizeof(buf), "k=4 Disphen   (R=%.4f)", R);
        test_config(buf, R, 4, P);
    }
    double s5[5][4] = {
        { 1.0,  1.0,  1.0, -1.0/sqrt(5.0)},
        { 1.0, -1.0, -1.0, -1.0/sqrt(5.0)},
        {-1.0,  1.0, -1.0, -1.0/sqrt(5.0)},
        {-1.0, -1.0,  1.0, -1.0/sqrt(5.0)},
        { 0.0,  0.0,  0.0,  4.0/sqrt(5.0)}
    };
    for (int i = 0; i < 5; i++) {
        double nm = sqrt(s5[i][0]*s5[i][0] + s5[i][1]*s5[i][1] + s5[i][2]*s5[i][2] + s5[i][3]*s5[i][3]);
        for (int d = 0; d < 4; d++) s5[i][d] /= nm;
    }
    double Rs5[] = {0.550, 0.570, 0.590, 0.610, sqrt(2.0/5.0)};
    for (int t = 0; t < 5; t++) {
        double P[MAX_K][4] = {{0}};
        for (int i = 0; i < 5; i++) for (int d = 0; d < 4; d++) P[i][d] = s5[i][d] * Rs5[t];
        char buf[64]; snprintf(buf, sizeof(buf), "k=5 Reg-4Simp (R=%.4f)", Rs5[t]);
        test_config(buf, Rs5[t], 5, P);
    }
    return 0;
}
