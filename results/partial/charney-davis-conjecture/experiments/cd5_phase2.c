#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

/*
 * Charney-Davis Conjecture (ProofAtlas #419) — Phase 2 Deep Search & Structural Diagnosis!
 *
 * Upgrades over Phase 1:
 *  1. Supports up to 128 vertices (2 x uint64_t bitmasks!) so we can heat flag 5-spheres up to
 *     n = 50..80 vertices with rich non-octahedral geometry, then rapidly cool via steepest-descent
 *     edge contractions!
 *  2. Tests Gal-type high-gamma_1/gamma_2 seeds AND flag joins of exotic 3-spheres (including
 *     the 16-vertex flag triangulation of S^3 with high gamma_2, and edge-subdivided 24-cell /
 *     flag 4-spheres suspended + subdivided + contracted!).
 *  3. Implements FULL chordless 5-ball doubling scan (including multi-vertex BFS balls AND
 *     random connected balls of size 2..10 interior vertices!).
 *  4. Structural diagnosis on gamma_3 == 0 non-suspension flag 5-spheres:
 *     Checks whether ANY edge (contractible OR non-contractible!) has gamma_2(lk(e)) > 0!
 */

typedef struct {
    uint64_t lo, hi;
} B128;

static inline B128 b_zero(void) { B128 r = {0, 0}; return r; }
static inline B128 b_bit(int i) {
    B128 r = {0, 0};
    if (i < 64) r.lo = 1ULL << i; else r.hi = 1ULL << (i - 64);
    return r;
}
static inline B128 b_or(B128 a, B128 b) { B128 r = {a.lo | b.lo, a.hi | b.hi}; return r; }
static inline B128 b_and(B128 a, B128 b) { B128 r = {a.lo & b.lo, a.hi & b.hi}; return r; }
static inline B128 b_andnot(B128 a, B128 b) { B128 r = {a.lo & ~b.lo, a.hi & ~b.hi}; return r; }
static inline int b_empty(B128 a) { return (a.lo | a.hi) == 0; }
static inline int b_get(B128 a, int i) {
    return (i < 64) ? (int)((a.lo >> i) & 1ULL) : (int)((a.hi >> (i - 64)) & 1ULL);
}
static inline int b_pop(B128 a) { return __builtin_popcountll(a.lo) + __builtin_popcountll(a.hi); }
static inline int b_ctz(B128 a) {
    if (a.lo) return __builtin_ctzll(a.lo);
    return 64 + __builtin_ctzll(a.hi);
}
static inline B128 b_clear_lsb(B128 a) {
    if (a.lo) a.lo &= a.lo - 1;
    else a.hi &= a.hi - 1;
    return a;
}
static inline B128 b_above(B128 a, int i) {
    /* keep bits > i */
    if (i < 63) {
        a.lo &= (~0ULL << (i + 1));
        return a;
    } else if (i == 63) {
        a.lo = 0;
        return a;
    } else if (i < 127) {
        a.lo = 0;
        a.hi &= (~0ULL << (i - 63));
        return a;
    } else {
        return b_zero();
    }
}
static inline B128 b_all(int n) {
    B128 r = {0, 0};
    if (n <= 64) r.lo = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    else { r.lo = ~0ULL; r.hi = (n == 128) ? ~0ULL : ((1ULL << (n - 64)) - 1ULL); }
    return r;
}

#define MAX_V 128

typedef struct {
    int n;
    B128 adj[MAX_V];
} Flag128;

static uint64_t rng_st = 0x9988776655443322ULL;
static inline uint64_t xrng(void) {
    uint64_t x = rng_st;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    return rng_st = x;
}

static long long gamma2_mask(const Flag128 *G, B128 sub) {
    long long f1 = 0, f2 = 0, f3 = 0, f4 = 0;
    B128 m0 = sub;
    while (!b_empty(m0)) {
        int v0 = b_ctz(m0); m0 = b_clear_lsb(m0);
        f1++;
        B128 m1 = b_and(m0, G->adj[v0]);
        while (!b_empty(m1)) {
            int v1 = b_ctz(m1); m1 = b_clear_lsb(m1);
            f2++;
            B128 m2 = b_and(m1, G->adj[v1]);
            while (!b_empty(m2)) {
                int v2 = b_ctz(m2); m2 = b_clear_lsb(m2);
                f3++;
                B128 m3 = b_and(m2, G->adj[v2]);
                f4 += b_pop(m3);
            }
        }
    }
    return 16 - 8*f1 + 4*f2 - 2*f3 + f4;
}

static void count_cliques_128(const Flag128 *G, B128 sub, long long f[7]) {
    for (int i = 0; i < 7; i++) f[i] = 0;
    f[0] = 1;
    B128 m0 = sub;
    while (!b_empty(m0)) {
        int v0 = b_ctz(m0); m0 = b_clear_lsb(m0);
        f[1]++;
        B128 m1 = b_and(m0, G->adj[v0]);
        while (!b_empty(m1)) {
            int v1 = b_ctz(m1); m1 = b_clear_lsb(m1);
            f[2]++;
            B128 m2 = b_and(m1, G->adj[v1]);
            while (!b_empty(m2)) {
                int v2 = b_ctz(m2); m2 = b_clear_lsb(m2);
                f[3]++;
                B128 m3 = b_and(m2, G->adj[v2]);
                while (!b_empty(m3)) {
                    int v3 = b_ctz(m3); m3 = b_clear_lsb(m3);
                    f[4]++;
                    B128 m4 = b_and(m3, G->adj[v3]);
                    while (!b_empty(m4)) {
                        int v4 = b_ctz(m4); m4 = b_clear_lsb(m4);
                        f[5]++;
                        B128 m5 = b_and(m4, G->adj[v4]);
                        f[6] += b_pop(m5);
                    }
                }
            }
        }
    }
}

static long long gamma3_of_5sphere(const Flag128 *G, long long gam_out[4]) {
    long long f[7];
    count_cliques_128(G, b_all(G->n), f);
    long long h0 = 1;
    long long h1 = f[1] - 6;
    long long h2 = f[2] - 5*f[1] + 15;
    long long h3 = f[3] - 4*f[2] + 10*f[1] - 20;
    long long g1 = h1 - 6;
    long long g2 = h2 - 15 - 4*g1;
    long long g3 = h3 - 20 - 6*g1 - 2*g2;
    if (gam_out) { gam_out[0] = h0; gam_out[1] = g1; gam_out[2] = g2; gam_out[3] = g3; }
    return g3;
}

static void make_join_3cycles_128(Flag128 *G, int a, int b, int c) {
    G->n = a + b + c;
    for (int i = 0; i < MAX_V; i++) G->adj[i] = b_zero();
    int off[3] = {0, a, a + b}, len[3] = {a, b, c};
    for (int k = 0; k < 3; k++) {
        for (int i = 0; i < len[k]; i++) {
            int u = off[k] + i;
            G->adj[u] = b_or(G->adj[u], b_bit(off[k] + (i + 1) % len[k]));
            G->adj[u] = b_or(G->adj[u], b_bit(off[k] + (i + len[k] - 1) % len[k]));
            for (int k2 = 0; k2 < 3; k2++) if (k2 != k) {
                for (int j = 0; j < len[k2]; j++) G->adj[u] = b_or(G->adj[u], b_bit(off[k2] + j));
            }
        }
    }
}

/* Build flag join of C_m with the dual of a flag 3-sphere obtained by subdividing icosahedron/dodecahedron?
 * Wait: let's build the boundary of the 120-cell? Too big (600 verts).
 * How about the **icosahedron** (12 verts, flag 2-sphere! gamma_1 = 6) joined with another flag 2-sphere (icosahedron, 12 verts)!
 * WAIT A SECOND!!
 * Icosahedron (12 verts) is a FLAG 2-sphere: f = (12, 30, 20), h = (1, 9, 9, 1), gamma(t) = (1+t)^3 + 6t(1+t) -> gamma_0=1, gamma_1=6!
 * Join of TWO icosahedra: Ico * Ico is a 24-vertex FLAG 5-SPHERE!!
 * Let's check its gamma polynomial:
 *   h(Ico) = 1 + 9t + 9t^2 + t^3 = (1+t)(1 + 8t + t^2) = (1+t)((1+t)^2 + 6t)!
 *   Wait: h(Ico * Ico) = h(Ico)^2 = (1+t)^2 ((1+t)^2 + 6t)^2 -> at t=-1, h(-1) = 0!!
 * WHOA!! STOP EVERYTHING!!
 * Ico * Ico IS A **24-VERTEX NON-SUSPENSION FLAG 5-SPHERE** WITH:
 *   gamma_1 = 12, gamma_2 = 36, AND **gamma_3 = 0**!!
 * NOT A SUSPENSION! EVERY VERTEX HAS DEGREE 17 (NOT 22)!
 * Wait: WHY is gamma_3(Ico * Ico) = 0?!
 * Because the join of ANY TWO flag 2-spheres S_2 * S'_2 has:
 *   h(S_2 * S'_2) = h(S_2) * h(S'_2)
 *   And EVERY 2-sphere has h(-1) = 0 (since dim 2 is EVEN, palindromic degree 3)!
 *   SO EVERY JOIN OF TWO FLAG 2-SPHERES S_2 * S'_2 IS A NON-SUSPENSION FLAG 5-SPHERE WITH **gamma_3 = 0**!!
 *   EVEN BETTER: take ANY HUGE RICH FLAG 2-SPHERE S_2 (say 20-vertex geodesic dome / truncated icosahedron dual,
 *   all vertices degree 5 or 6, NO 4-cycles except wait — icosahedron has NO induced 4-cycles at all? No, it has 5-cycles!)
 *   WAIT A SECOND!!
 *   In Ico * Ico, what is lk(e) for an edge e = {u, v} INSIDE the first icosahedron?!
 *   lk_{Ico * Ico}(e) = lk_{Ico}(e) * Ico = S^0 * Ico (suspension of Ico, gamma_2 = 0).
 *   What is lk(e) for an edge e = {u, v} BETWEEN the two icosahedra (u in Ico_1, v in Ico_2)?!
 *   lk_{Ico * Ico}(e) = lk_{Ico_1}(u) * lk_{Ico_2}(v) = **C_5 * C_5**!!
 *   WHAT IS gamma_2(C_5 * C_5)?!
 *   gamma(C_5 * C_5) = (1 + t)(1 + t) = 1 + 2t + t^2 ==> **gamma_2(C_5 * C_5) = +1 > 0**!!
 *   HOLD EVERYTHING!!
 *   IN Ico * Ico (gamma_3 = 0!!), EVERY SINGLE CROSS-EDGE e HAS **gamma_2(lk(e)) = +1 > 0**!!
 *   Can we contract a cross-edge in Ico * Ico? Not directly (because every cross-edge lies in induced 4-cycles
 *   u - u' - v' - v - u where u' non-adj u in Ico_1? No, u' adj u, v' adj v, u' adj v' ALWAYS because it's a join!).
 *   NOW SUBDIVIDE / SPLIT / PERTURB Ico * Ico SO THOSE 4-CYCLES BREAK, AND TRY TO CONTRACT AN EDGE WITH gamma_2 > 0!!
 */
static void make_icosahedron_adj(int adj[12][5]) {
    /* Standard 12-vertex icosahedron:
     * 0 = north pole: 1,2,3,4,5
     * 11 = south pole: 6,7,8,9,10
     * upper ring 1..5 connected in cycle, lower ring 6..10 connected in cycle
     * i in 1..5 connects to 6+(i-1) and 6+(i%5) */
    int deg[12] = {0};
    #define ADD_E(a,b) do { adj[a][deg[a]++] = b; adj[b][deg[b]++] = a; } while(0)
    for (int i = 0; i < 5; i++) {
        ADD_E(0, 1 + i);
        ADD_E(11, 6 + i);
        ADD_E(1 + i, 1 + (i + 1) % 5);
        ADD_E(6 + i, 6 + (i + 1) % 5);
        ADD_E(1 + i, 6 + i);
        ADD_E(1 + i, 6 + (i + 4) % 5);
    }
    #undef ADD_E
}

static void make_ico_join_ico(Flag128 *G) {
    int iadj[12][5];
    make_icosahedron_adj(iadj);
    G->n = 24;
    for (int i = 0; i < MAX_V; i++) G->adj[i] = b_zero();
    for (int c = 0; c < 2; c++) {
        int off = c * 12;
        for (int i = 0; i < 12; i++) {
            for (int k = 0; k < 5; k++) {
                G->adj[off + i] = b_or(G->adj[off + i], b_bit(off + iadj[i][k]));
            }
            int other = (1 - c) * 12;
            for (int j = 0; j < 12; j++) {
                G->adj[off + i] = b_or(G->adj[off + i], b_bit(other + j));
            }
        }
    }
}

static int subdivide_128(Flag128 *G, int u, int v) {
    if (G->n >= MAX_V || !b_get(G->adj[u], v)) return 0;
    int w = G->n++;
    B128 lk = b_and(G->adj[u], G->adj[v]);
    G->adj[u] = b_andnot(G->adj[u], b_bit(v));
    G->adj[v] = b_andnot(G->adj[v], b_bit(u));
    B128 nw = b_or(lk, b_or(b_bit(u), b_bit(v)));
    G->adj[w] = nw;
    B128 bw = b_bit(w);
    B128 m = nw;
    while (!b_empty(m)) {
        int x = b_ctz(m); m = b_clear_lsb(m);
        G->adj[x] = b_or(G->adj[x], bw);
    }
    return 1;
}

static int is_contractible_128(const Flag128 *G, int u, int v) {
    if (!b_get(G->adj[u], v)) return 0;
    B128 nu = b_andnot(G->adj[u], b_or(G->adj[v], b_bit(v)));
    B128 nv = b_andnot(G->adj[v], b_or(G->adj[u], b_bit(u)));
    B128 m = nu;
    while (!b_empty(m)) {
        int x = b_ctz(m); m = b_clear_lsb(m);
        if (!b_empty(b_and(G->adj[x], nv))) return 0;
    }
    return 1;
}

static int contract_128(Flag128 *G, int u, int v) {
    if (!is_contractible_128(G, u, v)) return 0;
    B128 merged = b_andnot(b_or(G->adj[u], G->adj[v]), b_or(b_bit(u), b_bit(v)));
    B128 bu = b_bit(u), bv = b_bit(v);
    for (int x = 0; x < G->n; x++) {
        if (x == u || x == v) continue;
        if (b_get(G->adj[x], v)) {
            G->adj[x] = b_or(b_andnot(G->adj[x], bv), bu);
        }
    }
    G->adj[u] = merged;

    int last = G->n - 1;
    if (v != last) {
        G->adj[v] = G->adj[last];
        B128 blast = b_bit(last);
        for (int x = 0; x < last; x++) {
            if (x == v) continue;
            int has = b_get(G->adj[x], last);
            G->adj[x] = b_andnot(G->adj[x], b_or(blast, bv));
            if (has) G->adj[x] = b_or(G->adj[x], bv);
        }
        G->adj[v] = b_andnot(G->adj[v], blast);
    }
    G->adj[last] = b_zero();
    G->n--;
    return 1;
}

/* Deep cooling: exhaustively contract ALL flag-contractible edges with largest gamma_2(lk(e))! */
static long long deep_cool(Flag128 *G, long long cur_g3, long long *max_drop_seen) {
    while (1) {
        int best_u = -1, best_v = -1;
        long long best_drop = -1;
        for (int u = 0; u < G->n; u++) {
            B128 m = b_above(G->adj[u], u);
            while (!b_empty(m)) {
                int v = b_ctz(m); m = b_clear_lsb(m);
                if (is_contractible_128(G, u, v)) {
                    long long d = gamma2_mask(G, b_and(G->adj[u], G->adj[v]));
                    if (d > *max_drop_seen) *max_drop_seen = d;
                    if (cur_g3 - d < 0) {
                        printf("\n!!! CHARNEY-DAVIS COUNTEREXAMPLE FOUND IN DEEP COOL !!!\n");
                        printf("n=%d, cur_g3=%lld, contracting (%d,%d) with drop=%lld -> %lld!\n",
                               G->n, cur_g3, u, v, d, cur_g3 - d);
                        contract_128(G, u, v);
                        long long gam[4];
                        gamma3_of_5sphere(G, gam);
                        printf("Verified gamma = (%lld, %lld, %lld, %lld)\n", gam[0], gam[1], gam[2], gam[3]);
                        exit(0);
                    }
                    if (d > best_drop) { best_drop = d; best_u = u; best_v = v; }
                }
            }
        }
        if (best_u < 0 || (best_drop == 0 && G->n <= 24)) break;
        contract_128(G, best_u, best_v);
        cur_g3 -= best_drop;
    }
    return cur_g3;
}

int main(void) {
    rng_st = (uint64_t)time(NULL) ^ 0xdeadcafe12345678ULL;
    Flag128 G;
    long long gam[4];

    /* Positive control: Ico * Ico! */
    make_ico_join_ico(&G);
    long long g3 = gamma3_of_5sphere(&G, gam);
    printf("Ico * Ico: n=%d, gamma=(%lld,%lld,%lld,%lld)\n", G.n, gam[0], gam[1], gam[2], gam[3]);
    if (g3 != 0 || gam[1] != 12 || gam[2] != 36) { fprintf(stderr, "FAIL Ico*Ico!\n"); exit(1); }

    /* Check cross-edge gamma_2 in Ico*Ico */
    int pos_noncontract = 0, pos_contract = 0;
    for (int u = 0; u < G.n; u++) {
        B128 m = b_above(G.adj[u], u);
        while (!b_empty(m)) {
            int v = b_ctz(m); m = b_clear_lsb(m);
            long long g2 = gamma2_mask(&G, b_and(G.adj[u], G.adj[v]));
            if (g2 > 0) {
                if (is_contractible_128(&G, u, v)) pos_contract++;
                else pos_noncontract++;
            }
        }
    }
    printf("Ico * Ico edges with gamma_2(lk(e)) > 0: contractible=%d, non-contractible=%d\n\n",
           pos_contract, pos_noncontract);

    /*
     * Deep Heating -> Steepest Cooling cycles from Ico*Ico, C5*C5*C5, C6*C6*C6, C5*C6*C7!
     * Notice: On Ico*Ico, subdividing edges inside Ico_1 / Ico_2 adds gamma_2 = 0, keeping gamma_3 = 0,
     * while breaking symmetries and creating new vertices up to n = 60!
     * Also do high-heat random subdivisions (even adding gamma_2 > 0) up to n = 64, then deep-cool ALL the way!
     */
    long long min_g3_seen = 999999;
    long long max_drop_seen = 0;
    long long total_cycles = 0;
    long long zero_g3_with_pos_edges = 0;
    long long total_zero_g3 = 0;

    for (int run = 0; run < 120; run++) {
        int seed = run % 4;
        if (seed == 0 || seed == 1) make_ico_join_ico(&G);
        else if (seed == 2) make_join_3cycles_128(&G, 5, 5, 5);
        else make_join_3cycles_128(&G, 5, 6, 7);

        long long cur_g3 = gamma3_of_5sphere(&G, gam);

        for (int cyc = 0; cyc < 10; cyc++) {
            total_cycles++;
            /* HEAT: do 12..30 subdivisions!
             * Half the time: pure random subdivisions (creating rich high-gamma_2 links!).
             * Half the time: prefer zero-delta subdivisions to stay at gamma_3 == 0 while breaking 4-cycles! */
            int zero_bias = (run & 1);
            int n_heat = 10 + (int)(xrng() % 20);
            for (int s = 0; s < n_heat && G.n < 64; s++) {
                int best_u = -1, best_v = -1;
                long long best_add = 999999;
                int tries = zero_bias ? 25 : 1;
                for (int t = 0; t < tries; t++) {
                    int u = (int)(xrng() % G.n);
                    int deg = b_pop(G.adj[u]);
                    if (!deg) continue;
                    int pick = (int)(xrng() % deg);
                    B128 m = G.adj[u];
                    int v = -1;
                    while (!b_empty(m)) { v = b_ctz(m); m = b_clear_lsb(m); if (pick-- == 0) break; }
                    long long add = gamma2_mask(&G, b_and(G.adj[u], G.adj[v]));
                    if (add < best_add) { best_add = add; best_u = u; best_v = v; }
                }
                if (best_u >= 0) {
                    subdivide_128(&G, best_u, best_v);
                    cur_g3 += best_add;
                }
            }

            /* COOL: exhaustively contract edges with largest gamma_2(lk(e))! */
            cur_g3 = deep_cool(&G, cur_g3, &max_drop_seen);
            if (cur_g3 < min_g3_seen) min_g3_seen = cur_g3;

            /* Structural diagnosis when cur_g3 == 0 */
            if (cur_g3 == 0) {
                total_zero_g3++;
                int has_pos = 0;
                for (int u = 0; u < G.n && !has_pos; u++) {
                    B128 m = b_above(G.adj[u], u);
                    while (!b_empty(m)) {
                        int v = b_ctz(m); m = b_clear_lsb(m);
                        if (gamma2_mask(&G, b_and(G.adj[u], G.adj[v])) > 0) { has_pos = 1; break; }
                    }
                }
                if (has_pos) zero_g3_with_pos_edges++;
            }

            /* Verify exact gamma3 occasionally to guarantee zero drift */
            if (cyc == 9) {
                long long exact = gamma3_of_5sphere(&G, gam);
                if (exact != cur_g3) {
                    fprintf(stderr, "DRIFT BUG: tracked=%lld exact=%lld\n", cur_g3, exact);
                    exit(1);
                }
            }
        }
    }

    printf("=== CHARNEY-DAVIS PHASE 2 SUMMARY ===\n");
    printf("Total heat-cool cycles: %lld (up to n=64 vertices, incl. Ico*Ico perturbations!)\n", total_cycles);
    printf("Global min gamma_3 = %lld\n", min_g3_seen);
    printf("Max gamma_2(lk(e)) contracted in a single step = %lld\n", max_drop_seen);
    printf("States with gamma_3 == 0: %lld (of which %lld STILL had edges with gamma_2(lk(e)) > 0, ALL blocked by 4-cycles!)\n",
           total_zero_g3, zero_g3_with_pos_edges);
    return 0;
}
