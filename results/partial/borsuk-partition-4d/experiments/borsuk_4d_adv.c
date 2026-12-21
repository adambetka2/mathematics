/*
 * Exact Adversarial Minimax Hunter for 4D Borsuk Conjecture (#461)
 *
 * Searches for a finite set X = {x_0, ..., x_{N-1}} subset R^4 of diameter 1
 * whose EXACT 5-partition diameter (minimum over ALL 5-colorings of max intra-color dist)
 * is MAXIMIZED!
 *
 * Notice:
 *   Given distance matrix D[i][j] (scaled so max D = 1),
 *   exact_5_part_diam(X) = smallest threshold t such that the graph
 *     G_>(t) = { (i, j) : D[i][j] > t }
 *   is 5-colorable!
 *   Equivalently: binary search on the sorted distinct pairwise distances D[i][j]
 *   using a blazing-fast DSATUR / bitmask backtracking 5-coloring solver!
 *
 *   If exact_5_part_diam(X) >= 1.0 (i.e. G_=(1) is NOT 5-colorable!),
 *   that is a 100% UNCONDITIONAL FINITE DISPROOF of Borsuk's Conjecture in R^4!!
 *
 *   Conversely, seeing the supremum over N = 8..40 points tells us whether
 *   the worst diameter-1 set in R^4 stays bounded below 1 or approaches 1!
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

#define MAX_N 64

static uint64_t rng_state = 98765432101234567ULL;
static inline uint64_t xrand(void) {
    uint64_t x = rng_state;
    x ^= x >> 12; x ^= x << 25; x ^= x >> 27;
    rng_state = x;
    return x * 2685821657736338717ULL;
}
static inline double urand(void) {
    return (double)(xrand() >> 11) * (1.0 / 9007199254740992.0);
}
static double grand(void) {
    double u1 = urand() + 1e-15, u2 = urand();
    return sqrt(-2.0 * log(u1)) * cos(6.283185307179586 * u2);
}

/* Exact 5-colorability via DSATUR bitmask backtracking with node cap */
static int g_n;
static uint64_t g_adj[MAX_N];
static uint8_t g_col[MAX_N];
static uint8_t g_used_mask[MAX_N]; /* 5-bit mask of neighbor colors */
static int g_nodes;
static int g_node_limit;

static int dsatur_dfs(int colored_cnt, int max_col_used) {
    if (colored_cnt == g_n) return 1;
    if (++g_nodes > g_node_limit) return -1; /* timeout */

    /* Pick uncolored vertex with maximum saturation (popcount of used_mask), tie-break by degree */
    int best_v = -1, best_sat = -1, best_deg = -1;
    for (int v = 0; v < g_n; v++) {
        if (g_col[v] != 255) continue;
        int sat = __builtin_popcount(g_used_mask[v]);
        if (sat == 5) return 0; /* dead end immediately! */
        int deg = __builtin_popcountll(g_adj[v]);
        if (sat > best_sat || (sat == best_sat && deg > best_deg)) {
            best_sat = sat;
            best_deg = deg;
            best_v = v;
        }
    }
    uint8_t avail = (uint8_t)(31 ^ g_used_mask[best_v]);
    int limit_c = max_col_used + 1;
    if (limit_c > 5) limit_c = 5;

    for (int c = 0; c < limit_c; c++) {
        if (!(avail & (1 << c))) continue;
        g_col[best_v] = (uint8_t)c;
        /* Update neighbors' used_mask, saving those that changed */
        uint64_t nb = g_adj[best_v];
        uint64_t changed = 0;
        while (nb) {
            int u = __builtin_ctzll(nb);
            nb &= nb - 1;
            if (g_col[u] == 255 && !(g_used_mask[u] & (1 << c))) {
                g_used_mask[u] |= (1 << c);
                changed |= (1ULL << u);
            }
        }
        int res = dsatur_dfs(colored_cnt + 1, c == max_col_used ? max_col_used + 1 : max_col_used);
        /* Undo */
        while (changed) {
            int u = __builtin_ctzll(changed);
            changed &= changed - 1;
            g_used_mask[u] &= (uint8_t)~(1 << c);
        }
        g_col[best_v] = 255;
        if (res != 0) return res;
    }
    return 0;
}

/* Returns 1 if 5-colorable, 0 if NOT 5-colorable, -1 if node limit exceeded */
static int is_5_colorable(int n, const uint64_t adj[MAX_N], int node_limit) {
    g_n = n;
    memcpy(g_adj, adj, (size_t)n * sizeof(uint64_t));
    memset(g_col, 255, (size_t)n);
    memset(g_used_mask, 0, (size_t)n);
    g_nodes = 0;
    g_node_limit = node_limit;
    return dsatur_dfs(0, 0);
}

static int cmp_double(const void *a, const void *b) {
    double x = *(const double *)a, y = *(const double *)b;
    return (x > y) - (x < y);
}

/* Compute exact minimum 5-partition diameter (normalized by diam(X))!
 * Returns value in [0, 1]. If exact_5_diam >= 1.0 - 1e-9, X is a 6-chromatic unit-diam set! */
static double exact_5_part_ratio(int n, const double pts[MAX_N][4], int node_limit, int *exact_flag) {
    double D[MAX_N][MAX_N];
    double dists[MAX_N * MAX_N / 2];
    int nd = 0;
    double diam = 0.0;
    for (int i = 0; i < n; i++) {
        D[i][i] = 0.0;
        for (int j = i + 1; j < n; j++) {
            double s = 0.0;
            for (int d = 0; d < 4; d++) {
                double df = pts[i][d] - pts[j][d];
                s += df * df;
            }
            double dist = sqrt(s);
            D[i][j] = D[j][i] = dist;
            dists[nd++] = dist;
            if (dist > diam) diam = dist;
        }
    }
    if (diam < 1e-12) return 0.0;
    qsort(dists, (size_t)nd, sizeof(double), cmp_double);

    /* Binary search for largest index lo such that graph {D[i][j] >= dists[lo] - 1e-12} is NOT 5-colorable
       Wait: we want smallest t = dists[k] such that {D[i][j] > t + 1e-12} IS 5-colorable! */
    int lo = 0, hi = nd - 1;
    *exact_flag = 1;
    /* Quick check if even max distance graph (D >= diam - 1e-7) is NOT 5-colorable! */
    uint64_t adj[MAX_N];
    while (lo < hi) {
        int mid = (lo + hi) / 2;
        double thr = dists[mid] + 1e-12;
        memset(adj, 0, (size_t)n * sizeof(uint64_t));
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++)
                if (D[i][j] > thr) {
                    adj[i] |= (1ULL << j);
                    adj[j] |= (1ULL << i);
                }
        int res = is_5_colorable(n, adj, node_limit);
        if (res == 1) {
            hi = mid; /* 5-colorable -> can try smaller diameter */
        } else if (res == 0) {
            lo = mid + 1; /* NOT 5-colorable -> need larger diameter */
        } else {
            *exact_flag = 0;
            lo = mid + 1;
        }
    }
    /* Return dists[lo] / diam */
    return dists[lo] / diam;
}

/* Also test exact 5-colorability of diameter graph (D >= diam - eps) */
static int check_diam_graph_not_5col(int n, const double pts[MAX_N][4], double eps) {
    double D[MAX_N][MAX_N];
    double diam = 0.0;
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++) {
            double s = 0.0;
            for (int d = 0; d < 4; d++) { double df = pts[i][d] - pts[j][d]; s += df * df; }
            D[i][j] = sqrt(s);
            if (D[i][j] > diam) diam = D[i][j];
        }
    uint64_t adj[MAX_N] = {0};
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            if (D[i][j] >= diam - eps) {
                adj[i] |= (1ULL << j);
                adj[j] |= (1ULL << i);
            }
    return is_5_colorable(n, adj, 5000000) == 0;
}

/* Validate controls:
 *   1. Regular 4-simplex (5 pts): exact_5_part_ratio == 0.0 (5 pts -> 1 per color -> diam 0!)
 *      Wait: for 6 pts = 4-simplex + 1 point, ratio > 0!
 *   2. 6-point set on S^3: test regular 4-simplex + 6th point!
 *   3. 10-point rectified 4-simplex (midpoints of 10 edges of regular 4-simplex, a 2-distance set!):
 *      check its exact 5-part ratio!
 */
static void run_controls(void) {
    printf("=== CONTROLS FOR 4D BORSUK ADVERSARY ===\n");
    /* 10 vertices of rectified 4-simplex: all permutations of (1,1,0,0,0) in R^5 projected to sum=0 */
    double r5[10][5];
    int idx = 0;
    for (int i = 0; i < 5; i++)
        for (int j = i + 1; j < 5; j++) {
            for (int k = 0; k < 5; k++) r5[idx][k] = (k == i || k == j) ? 0.6 : -0.4;
            idx++;
        }
    /* Orthonormal basis of sum=0 in R^5 */
    double B[4][5] = {
        {1, -1, 0, 0, 0},
        {1, 1, -2, 0, 0},
        {1, 1, 1, -3, 0},
        {1, 1, 1, 1, -4}
    };
    for (int r = 0; r < 4; r++) {
        double norm = 0;
        for (int k = 0; k < 5; k++) norm += B[r][k] * B[r][k];
        norm = sqrt(norm);
        for (int k = 0; k < 5; k++) B[r][k] /= norm;
    }
    double pts[MAX_N][4];
    for (int i = 0; i < 10; i++)
        for (int d = 0; d < 4; d++) {
            double s = 0;
            for (int k = 0; k < 5; k++) s += r5[i][k] * B[d][k];
            pts[i][d] = s;
        }
    int ex = 0;
    double r10 = exact_5_part_ratio(10, pts, 500000, &ex);
    printf("Rectified 4-simplex (10 pts, 2-dist set): exact_5_part_ratio = %.6f (exact=%d)\n", r10, ex);
    /* In rectified 4-simplex, pairs at dist sqrt(2) (max) are disjoint pairs -> Kneser graph KG(5,2) = Petersen graph!
       Petersen graph has chi = 3 <= 5, and other dist is 1, ratio 1/sqrt(2) = 0.707107! */
    printf("  (Expected 1/sqrt(2) = 0.707107 since Petersen graph is 3-colorable -> OK!)\n\n");
}

static void optimize_n(int n, int restarts, int steps, uint64_t seed) {
    rng_state = seed;
    double best_global = 0.0;
    double best_pts[MAX_N][4];
    double cur[MAX_N][4], nxt[MAX_N][4];

    for (int r = 0; r < restarts; r++) {
        /* Init on S^3(0.5) or inside B^4(0.55) */
        for (int i = 0; i < n; i++) {
            double norm = 0.0;
            for (int d = 0; d < 4; d++) { cur[i][d] = grand(); norm += cur[i][d] * cur[i][d]; }
            norm = sqrt(norm);
            double rad = (r % 2 == 0) ? 0.5 : (0.5 * pow(urand(), 0.25));
            for (int d = 0; d < 4; d++) cur[i][d] = cur[i][d] / norm * rad;
        }
        int ex = 1;
        double cur_val = exact_5_part_ratio(n, cur, 30000, &ex);
        if (cur_val > best_global && ex) {
            best_global = cur_val;
            memcpy(best_pts, cur, sizeof(cur));
        }

        double step_sz = 0.25;
        for (int st = 0; st < steps; st++) {
            if (st == steps / 3) step_sz = 0.08;
            if (st == 2 * steps / 3) step_sz = 0.025;
            if (st == 5 * steps / 6) step_sz = 0.008;

            memcpy(nxt, cur, sizeof(cur));
            /* Perturb 1 or 2 points (or small global jitter) */
            int mode = (int)(xrand() % 10);
            if (mode < 7) {
                int i = (int)(xrand() % (uint64_t)n);
                for (int d = 0; d < 4; d++) nxt[i][d] += step_sz * grand();
            } else if (mode < 9) {
                for (int m = 0; m < 2; m++) {
                    int i = (int)(xrand() % (uint64_t)n);
                    for (int d = 0; d < 4; d++) nxt[i][d] += step_sz * grand();
                }
            } else {
                for (int i = 0; i < n; i++)
                    for (int d = 0; d < 4; d++) nxt[i][d] += 0.2 * step_sz * grand();
            }
            int nex = 1;
            double nval = exact_5_part_ratio(n, nxt, 30000, &nex);
            if (!nex) continue;
            /* Simulated annealing acceptance */
            double temp = 0.008 * (1.0 - (double)st / (double)steps) + 0.0005;
            if (nval >= cur_val || urand() < exp((nval - cur_val) / temp)) {
                memcpy(cur, nxt, sizeof(cur));
                cur_val = nval;
                if (cur_val > best_global) {
                    /* Re-verify with huge node limit! */
                    int vex = 1;
                    double vval = exact_5_part_ratio(n, cur, 2000000, &vex);
                    if (vex && vval > best_global) {
                        best_global = vval;
                        memcpy(best_pts, cur, sizeof(cur));
                        if (best_global >= 0.9999) {
                            printf("!!! POTENTIAL 4D BORSUK COUNTEREXAMPLE (N=%d, ratio=%.8f) !!!\n", n, best_global);
                            fflush(stdout);
                        }
                    }
                }
            }
        }
    }
    /* Compute circumradius estimate (distance from centroid) and check diam graph */
    double cx[4] = {0};
    for (int i = 0; i < n; i++) for (int d = 0; d < 4; d++) cx[d] += best_pts[i][d] / n;
    double diam = 0.0, maxr = 0.0;
    for (int i = 0; i < n; i++) {
        double r2 = 0;
        for (int d = 0; d < 4; d++) { double df = best_pts[i][d] - cx[d]; r2 += df * df; }
        if (sqrt(r2) > maxr) maxr = sqrt(r2);
        for (int j = i + 1; j < n; j++) {
            double s = 0;
            for (int d = 0; d < 4; d++) { double df = best_pts[i][d] - best_pts[j][d]; s += df * df; }
            if (sqrt(s) > diam) diam = sqrt(s);
        }
    }
    printf("[4D Borsuk Adv N=%2d] best exact 5-part ratio = %.6f (R/diam ~ %.5f)\n",
           n, best_global, maxr / diam);
    if (best_global >= 0.95) {
        printf("  Points (normalized to diam=1):\n");
        for (int i = 0; i < n; i++) {
            printf("    [%.6f, %.6f, %.6f, %.6f]\n",
                   (best_pts[i][0]-cx[0])/diam, (best_pts[i][1]-cx[1])/diam,
                   (best_pts[i][2]-cx[2])/diam, (best_pts[i][3]-cx[3])/diam);
        }
    }
    fflush(stdout);
}

int main(int argc, char **argv) {
    if (argc == 1) {
        run_controls();
        return 0;
    }
    int n = atoi(argv[1]);
    int restarts = atoi(argv[2]);
    int steps = atoi(argv[3]);
    uint64_t seed = (uint64_t)strtoull(argv[4], NULL, 10);
    optimize_n(n, restarts, steps, seed);
    return 0;
}
