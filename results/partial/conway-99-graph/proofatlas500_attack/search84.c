#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

/*
 * Fast exact local search on the 84-vertex induced subgraph H = G[M(u)] of Conway's 99-graph!
 * H has 84 vertices = non-adjacent pairs {a, b} in N(u) (14 vertices, 7*K_2).
 * Exact target equations:
 *   1. A_M symmetric 0-1, diag 0, every row sum = 12 (2 star edges + 10 disjoint edges)
 *   2. B * A_M = C_14 * B  (14 x 84 exact star-neighbor counts: 1,1,1,1, 2,...,2)
 *   3. A_M^2 + A_M = R = 12 I + 2 J - B^T B  (84 x 84)
 * Notice: Every move is a single edge flip (u, v) in H (or 2-switch preserving degrees!),
 * and updating A_M^2 and B*A_M takes O(84) operations (~0.5 microseconds per move = 2M moves/sec!).
 */

static int pairs[84][2];
static int B[14][84];
static int R[84][84];       // Target A_M^2 + A_M
static int T_BA[14][84];    // Target B * A_M
static int A[84][84];
static int A2[84][84];      // Current A_M^2
static int BA[14][84];      // Current B * A_M
static int deg[84];

static uint64_t rng_state = 88172645463325252ULL;
static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    return rng_state = x;
}
static inline double rand_double(void) {
    return (xorshift64() >> 11) * (1.0 / 9007199254740992.0);
}

static void init_targets(void) {
    int idx = 0;
    for (int i = 0; i < 14; i++)
        for (int j = i + 1; j < 14; j++)
            if ((i / 2) != (j / 2)) {
                pairs[idx][0] = i;
                pairs[idx][1] = j;
                B[i][idx] = 1;
                B[j][idx] = 1;
                idx++;
            }
    // R = 12 I + 2 J - B^T B
    for (int x = 0; x < 84; x++) {
        for (int y = 0; y < 84; y++) {
            int btb = 0;
            for (int i = 0; i < 14; i++) btb += B[i][x] * B[i][y];
            R[x][y] = (x == y ? 12 : 0) + 2 - btb;
        }
    }
    // T_BA = (J_14 - A_N - I) * B
    for (int i = 0; i < 14; i++) {
        int ei = i / 2;
        for (int x = 0; x < 84; x++) {
            int e0 = pairs[x][0] / 2, e1 = pairs[x][1] / 2;
            T_BA[i][x] = (ei == e0 || ei == e1) ? 1 : 2;
        }
    }
}

static long long compute_energy(int w_ba) {
    long long e_r = 0, e_ba = 0;
    for (int x = 0; x < 84; x++) {
        for (int y = x; y < 84; y++) {
            int d = A2[x][y] + A[x][y] - R[x][y];
            e_r += (x == y ? 1LL : 2LL) * d * d;
        }
    }
    for (int i = 0; i < 14; i++)
        for (int x = 0; x < 84; x++) {
            int d = BA[i][x] - T_BA[i][x];
            e_ba += (long long)d * d;
        }
    return e_r + w_ba * e_ba;
}

static void recompute_aux(void) {
    memset(A2, 0, sizeof(A2));
    memset(BA, 0, sizeof(BA));
    memset(deg, 0, sizeof(deg));
    for (int x = 0; x < 84; x++) {
        for (int y = 0; y < 84; y++) {
            if (A[x][y]) {
                deg[x]++;
                int a = pairs[y][0], b = pairs[y][1];
                BA[a][x]++; BA[b][x]++;
                for (int z = 0; z < 84; z++) A2[x][z] += A[y][z];
            }
        }
    }
}

// Compute exact delta energy for flipping edge (u, v) (u < v), delta = +1 (add) or -1 (remove)
static long long delta_flip(int u, int v, int w_ba) {
    int delta = A[u][v] ? -1 : 1;
    long long dE_r = 0;
    // Entries of A2 + A that change:
    //   (u, u): A2[u][u] += delta
    //   (v, v): A2[v][v] += delta
    //   (u, v) and (v, u): A[u][v] += delta (A2[u][v] does NOT change since A[u][u]=A[v][v]=0!)
    //   For w != u, v:
    //     if A[v][w]: A2[u][w] and A2[w][u] change by +delta
    //     if A[u][w]: A2[v][w] and A2[w][v] change by +delta
    int old_uu = A2[u][u] - R[u][u];
    dE_r += (long long)(old_uu + delta)*(old_uu + delta) - (long long)old_uu*old_uu;
    int old_vv = A2[v][v] - R[v][v];
    dE_r += (long long)(old_vv + delta)*(old_vv + delta) - (long long)old_vv*old_vv;
    int old_uv = A2[u][v] + A[u][v] - R[u][v];
    dE_r += 2LL * ((long long)(old_uv + delta)*(old_uv + delta) - (long long)old_uv*old_uv);

    for (int w = 0; w < 84; w++) {
        if (w == u || w == v) continue;
        if (A[v][w]) {
            int old_uw = A2[u][w] + A[u][w] - R[u][w];
            dE_r += 2LL * ((long long)(old_uw + delta)*(old_uw + delta) - (long long)old_uw*old_uw);
        }
        if (A[u][w]) {
            int old_vw = A2[v][w] + A[v][w] - R[v][w];
            dE_r += 2LL * ((long long)(old_vw + delta)*(old_vw + delta) - (long long)old_vw*old_vw);
        }
    }
    // BA changes at:
    //   (pairs[v][0], u), (pairs[v][1], u), (pairs[u][0], v), (pairs[u][1], v) by +delta
    long long dE_ba = 0;
    int idx_i[4] = {pairs[v][0], pairs[v][1], pairs[u][0], pairs[u][1]};
    int idx_x[4] = {u, u, v, v};
    for (int t = 0; t < 4; t++) {
        int i = idx_i[t], x = idx_x[t];
        int old_d = BA[i][x] - T_BA[i][x];
        dE_ba += (long long)(old_d + delta)*(old_d + delta) - (long long)old_d*old_d;
    }
    return dE_r + w_ba * dE_ba;
}

static void apply_flip(int u, int v) {
    int delta = A[u][v] ? -1 : 1;
    A[u][v] += delta;
    A[v][u] += delta;
    deg[u] += delta;
    deg[v] += delta;
    A2[u][u] += delta;
    A2[v][v] += delta;
    for (int w = 0; w < 84; w++) {
        if (w == u || w == v) continue;
        if (A[v][w]) { A2[u][w] += delta; A2[w][u] += delta; }
        if (A[u][w]) { A2[v][w] += delta; A2[w][v] += delta; }
    }
    BA[pairs[v][0]][u] += delta;
    BA[pairs[v][1]][u] += delta;
    BA[pairs[u][0]][v] += delta;
    BA[pairs[u][1]][v] += delta;
}

int main(void) {
    init_targets();
    int w_ba = 4;
    long long global_best = 1e18;
    for (int restart = 0; restart < 12; restart++) {
        rng_state = 123456789ULL + restart * 999983ULL;
        memset(A, 0, sizeof(A));
        // Random init with ~504 edges (prob 504/3486 ~ 0.145)
        for (int u = 0; u < 84; u++)
            for (int v = u + 1; v < 84; v++)
                if (rand_double() < 0.145) A[u][v] = A[v][u] = 1;
        recompute_aux();
        long long E = compute_energy(w_ba);
        long long best_E = E;
        int steps = 1500000;
        double T0 = 6.0, T1 = 0.08;
        for (int s = 0; s < steps; s++) {
            double T = T0 * pow(T1 / T0, (double)s / steps);
            int u = xorshift64() % 84;
            int v = xorshift64() % 83;
            if (v >= u) v++;
            if (u > v) { int tmp = u; u = v; v = tmp; }
            long long dE = delta_flip(u, v, w_ba);
            if (dE <= 0 || rand_double() < exp(-(double)dE / T)) {
                apply_flip(u, v);
                E += dE;
                if (E < best_E) {
                    best_E = E;
                    if (best_E == 0) {
                        printf("FOUND CONWAY 99-GRAPH!! restart=%d step=%d\n", restart, s);
                        return 0;
                    }
                }
            }
        }
        // Verify exact energy consistency
        long long check_E = compute_energy(w_ba);
        // Compute pure R-error and BA-error at final state
        long long er = compute_energy(0);
        long long eba = (check_E - er) / w_ba;
        if (best_E < global_best) global_best = best_E;
        printf("restart %2d: best_E=%lld, final E=%lld (check=%lld, E_R=%lld, E_BA=%lld)\n",
               restart, best_E, E, check_E, er, eba);
    }
    printf("Global best energy across 12 restarts (18M flips): %lld\n", global_best);
    return 0;
}
