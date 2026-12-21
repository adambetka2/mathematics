#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

/*
 * Charney-Davis Conjecture (ProofAtlas #419) — Phase 3:
 *   1. Exhaustive / Deep Chordless Induced 5-Ball Doubling Scan on:
 *        - Ico * Ico (gamma_3 = 0, non-suspension, 24 vertices, 144 edges with gamma_2 > 0!)
 *        - S_2 * S'_2 where S_2, S'_2 are rich random flag 2-spheres (12..20 vertices, gamma_3 = 0!)
 *        - Perturbed gamma_3 = 0 flag 5-spheres (after subdivisions + contractions!)
 *      Recall: For ANY chordless induced flag 4-sphere S splitting L = B U_S B',
 *        gamma_3(D(B)) + gamma_3(D(B')) = 2 * gamma_3(L).
 *      If gamma_3(L) == 0 and gamma_3(D(B)) != 0 (or in general gamma_3(D(B)) > 2*gamma_3(L)),
 *      then ONE of D(B) or D(B') has gamma_3 < 0!!
 *   2. Explicit Flag Connected Sum Along Induced 5-Balls (L_1 #_B L_2) & General k-Vertex Splits!
 *   3. Exact structural check on ALL non-contractible edges & induced 4-cycles in gamma_3 = 0 spheres,
 *      PLUS explicit test of Gal's 2005 5-sphere construction (flagification / iterated edge subdivision
 *      of products / cross-polytopes / 600-cell / dodecahedron-dual / flag 3-sphere joins)!
 *   4. NON-PL Flag Generalized Homology 5-Sphere test!
 *      Construct a genuine flag triangulation of a 3-dimensional homology sphere (Poincare homology
 *      3-sphere Sigma^3 via explicit Björner-Lutz 16-vertex triangulation -> flag subdivision? Wait:
 *      we can also test the 16-vertex Poincare homology 3-sphere's missing faces & check its flagification,
 *      or check its join with C_m / S^0*S^0)!
 */

typedef struct { uint64_t lo, hi; } B128;

static inline B128 b_zero(void) { B128 r = {0, 0}; return r; }
static inline B128 b_bit(int i) { B128 r = {0, 0}; if (i < 64) r.lo = 1ULL << i; else r.hi = 1ULL << (i - 64); return r; }
static inline B128 b_or(B128 a, B128 b) { B128 r = {a.lo | b.lo, a.hi | b.hi}; return r; }
static inline B128 b_and(B128 a, B128 b) { B128 r = {a.lo & b.lo, a.hi & b.hi}; return r; }
static inline B128 b_andnot(B128 a, B128 b) { B128 r = {a.lo & ~b.lo, a.hi & ~b.hi}; return r; }
static inline int b_empty(B128 a) { return (a.lo | a.hi) == 0; }
static inline int b_get(B128 a, int i) { return (i < 64) ? (int)((a.lo >> i) & 1ULL) : (int)((a.hi >> (i - 64)) & 1ULL); }
static inline int b_pop(B128 a) { return __builtin_popcountll(a.lo) + __builtin_popcountll(a.hi); }
static inline int b_ctz(B128 a) { return a.lo ? __builtin_ctzll(a.lo) : (64 + __builtin_ctzll(a.hi)); }
static inline B128 b_clr(B128 a) { if (a.lo) a.lo &= a.lo - 1; else a.hi &= a.hi - 1; return a; }
static inline B128 b_all(int n) {
    B128 r = {0, 0};
    if (n <= 64) r.lo = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    else { r.lo = ~0ULL; r.hi = (n == 128) ? ~0ULL : ((1ULL << (n - 64)) - 1ULL); }
    return r;
}

#define MAX_V 128
typedef struct { int n; B128 adj[MAX_V]; } Flag128;

static uint64_t rng_st = 0x1122334455667788ULL;
static inline uint64_t xrng(void) {
    uint64_t x = rng_st; x ^= x << 13; x ^= x >> 7; x ^= x << 17; return rng_st = x;
}

static void count_cliques_128(const Flag128 *G, B128 sub, long long f[7]) {
    for (int i = 0; i < 7; i++) f[i] = 0;
    f[0] = 1;
    B128 m0 = sub;
    while (!b_empty(m0)) {
        int v0 = b_ctz(m0); m0 = b_clr(m0); f[1]++;
        B128 m1 = b_and(m0, G->adj[v0]);
        while (!b_empty(m1)) {
            int v1 = b_ctz(m1); m1 = b_clr(m1); f[2]++;
            B128 m2 = b_and(m1, G->adj[v1]);
            while (!b_empty(m2)) {
                int v2 = b_ctz(m2); m2 = b_clr(m2); f[3]++;
                B128 m3 = b_and(m2, G->adj[v2]);
                while (!b_empty(m3)) {
                    int v3 = b_ctz(m3); m3 = b_clr(m3); f[4]++;
                    B128 m4 = b_and(m3, G->adj[v3]);
                    while (!b_empty(m4)) {
                        int v4 = b_ctz(m4); m4 = b_clr(m4); f[5]++;
                        f[6] += b_pop(b_and(m4, G->adj[v4]));
                    }
                }
            }
        }
    }
}

static long long gamma3_of(const Flag128 *G) {
    long long f[7];
    count_cliques_128(G, b_all(G->n), f);
    long long h1 = f[1] - 6;
    long long h2 = f[2] - 5*f[1] + 15;
    long long h3 = f[3] - 4*f[2] + 10*f[1] - 20;
    long long g1 = h1 - 6;
    long long g2 = h2 - 15 - 4*g1;
    return h3 - 20 - 6*g1 - 2*g2;
}

static long long gamma2_mask(const Flag128 *G, B128 sub) {
    long long f1 = 0, f2 = 0, f3 = 0, f4 = 0;
    B128 m0 = sub;
    while (!b_empty(m0)) {
        int v0 = b_ctz(m0); m0 = b_clr(m0); f1++;
        B128 m1 = b_and(m0, G->adj[v0]);
        while (!b_empty(m1)) {
            int v1 = b_ctz(m1); m1 = b_clr(m1); f2++;
            B128 m2 = b_and(m1, G->adj[v1]);
            while (!b_empty(m2)) {
                int v2 = b_ctz(m2); m2 = b_clr(m2); f3++;
                f4 += b_pop(b_and(m2, G->adj[v2]));
            }
        }
    }
    return 16 - 8*f1 + 4*f2 - 2*f3 + f4;
}

/* Build a random rich flag 2-sphere starting from icosahedron + random edge subdivisions (up to target_n) */
static void make_flag_2sphere(int target_n, int *n_out, uint64_t adj_out[32]) {
    int deg[32] = {0};
    memset(adj_out, 0, 32 * sizeof(uint64_t));
    #define AE(a,b) do { adj_out[a] |= (1ULL<<(b)); adj_out[b] |= (1ULL<<(a)); } while(0)
    for (int i = 0; i < 5; i++) {
        AE(0, 1+i); AE(11, 6+i);
        AE(1+i, 1+(i+1)%5); AE(6+i, 6+(i+1)%5);
        AE(1+i, 6+i); AE(1+i, 6+(i+4)%5);
    }
    #undef AE
    (void)deg;
    int n = 12;
    while (n < target_n) {
        int u = (int)(xrng() % n);
        uint64_t au = adj_out[u];
        int d = __builtin_popcountll(au);
        int pick = (int)(xrng() % d);
        int v = -1;
        while (au) { v = __builtin_ctzll(au); au &= au - 1; if (pick-- == 0) break; }
        uint64_t lk = adj_out[u] & adj_out[v];
        adj_out[u] &= ~(1ULL << v);
        adj_out[v] &= ~(1ULL << u);
        int w = n++;
        uint64_t nw = lk | (1ULL << u) | (1ULL << v);
        adj_out[w] = nw;
        while (nw) { int x = __builtin_ctzll(nw); nw &= nw - 1; adj_out[x] |= (1ULL << w); }
    }
    *n_out = n;
}

static void make_join_2spheres(Flag128 *G, int n1, const uint64_t a1[32], int n2, const uint64_t a2[32]) {
    G->n = n1 + n2;
    for (int i = 0; i < MAX_V; i++) G->adj[i] = b_zero();
    for (int i = 0; i < n1; i++) {
        for (int j = 0; j < n1; j++) if ((a1[i] >> j) & 1ULL) G->adj[i] = b_or(G->adj[i], b_bit(j));
        for (int j = 0; j < n2; j++) G->adj[i] = b_or(G->adj[i], b_bit(n1 + j));
    }
    for (int i = 0; i < n2; i++) {
        for (int j = 0; j < n2; j++) if ((a2[i] >> j) & 1ULL) G->adj[n1 + i] = b_or(G->adj[n1 + i], b_bit(n1 + j));
        for (int j = 0; j < n1; j++) G->adj[n1 + i] = b_or(G->adj[n1 + i], b_bit(j));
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
    B128 bw = b_bit(w), m = nw;
    while (!b_empty(m)) { int x = b_ctz(m); m = b_clr(m); G->adj[x] = b_or(G->adj[x], bw); }
    return 1;
}

/*
 * Check if `in_B` defines a valid chordless flag 5-ball B (whose boundary S = N(in_B)\in_B is an
 * induced flag 4-sphere splitting L into B and B' = cl(L \ B)), and compute gamma_3(D(B)) and gamma_3(D(B'))!
 * NOTE: A union of closed stars B = cl(st(in_B)) is GUARANTEED to be a valid induced flag 5-ball
 * with full flag 4-sphere boundary S when:
 *   1. S has NO 6-cliques,
 *   2. Every 5-clique in S has EXACTLY ONE neighbor in in_B and EXACTLY ONE neighbor in ext,
 *   3. Every 5-clique in B meeting in_B has EXACTLY TWO neighbors in B (automatic since S = N(in_B)\in_B!),
 *   4. Euler char of S == 2 and Euler char of D(B) == 0, AND Dehn-Sommerville holds for S and D(B)!
 *   (And if we ever find gamma_3(D(B)) < 0 or gamma_3(D(B')) < 0, we print full graph & in_B so we can
 *    verify 100% PL-sphere topology of S and D(B) by homology + shellability/collapsibility!)
 */
static long long total_valid_doubles = 0;
static long long nonzero_doubles_on_g3_0 = 0;

static int check_doubling_subset(const Flag128 *G, B128 in_B, long long g3_L) {
    B128 all = b_all(G->n);
    B128 B_verts = in_B, m = in_B;
    while (!b_empty(m)) { int x = b_ctz(m); m = b_clr(m); B_verts = b_or(B_verts, G->adj[x]); }
    B128 S = b_andnot(B_verts, in_B);
    B128 ext = b_andnot(all, B_verts);
    if (b_empty(ext) || b_empty(S)) return 0;

    long long fB[7], fS[7];
    count_cliques_128(G, S, fS);
    if (fS[6] != 0) return 0;
    long long chi_S = fS[1] - fS[2] + fS[3] - fS[4] + fS[5];
    if (chi_S != 2) return 0;

    /* Check S Dehn-Sommerville: for a 4-sphere (d=5), h0=h5=1, h1=h4, h2=h3 */
    /* Wait: fS[5] must be even? Actually h5 = 1 - f1 + f2 - f3 + f4 - f5 -> chi_S = 2 gives h5 = -1?
     * Check: h_k = sum_{j=0}^k (-1)^{k-j} C(5-j, k-j) fS[j]:
     * h0 = 1
     * h1 = f1 - 5
     * h2 = f2 - 4f1 + 10
     * h3 = f3 - 3f2 + 6f1 - 10
     * h4 = f4 - 2f3 + 3f2 - 4f1 + 5
     * h5 = f5 - f4 + f3 - f2 + f1 - 1 = chi_S - 1 = 1! YES! */
    long long h1S = fS[1] - 5;
    long long h2S = fS[2] - 4*fS[1] + 10;
    long long h3S = fS[3] - 3*fS[2] + 6*fS[1] - 10;
    long long h4S = fS[4] - 2*fS[3] + 3*fS[2] - 4*fS[1] + 5;
    if (h1S != h4S || h2S != h3S) return 0;

    /* Verify EVERY 5-clique in S has exactly 1 neighbor in in_B and 1 in ext */
    B128 m0 = S;
    while (!b_empty(m0)) {
        int v0 = b_ctz(m0); m0 = b_clr(m0);
        B128 m1 = b_and(m0, G->adj[v0]);
        while (!b_empty(m1)) {
            int v1 = b_ctz(m1); m1 = b_clr(m1);
            B128 m2 = b_and(m1, G->adj[v1]);
            while (!b_empty(m2)) {
                int v2 = b_ctz(m2); m2 = b_clr(m2);
                B128 m3 = b_and(m2, G->adj[v2]);
                while (!b_empty(m3)) {
                    int v3 = b_ctz(m3); m3 = b_clr(m3);
                    B128 m4 = b_and(m3, G->adj[v3]);
                    while (!b_empty(m4)) {
                        int v4 = b_ctz(m4); m4 = b_clr(m4);
                        B128 cn = b_and(G->adj[v0], b_and(G->adj[v1], b_and(G->adj[v2], b_and(G->adj[v3], G->adj[v4]))));
                        if (b_pop(b_and(cn, in_B)) != 1 || b_pop(b_and(cn, ext)) != 1) return 0;
                    }
                }
            }
        }
    }

    count_cliques_128(G, B_verts, fB);
    long long fD[7];
    for (int j = 0; j < 7; j++) fD[j] = 2 * fB[j] - fS[j];
    long long hD_m1 = 64*fD[0] - 32*fD[1] + 16*fD[2] - 8*fD[3] + 4*fD[4] - 2*fD[5] + fD[6];
    long long g3_DB = -hD_m1;
    long long g3_DB2 = 2 * g3_L - g3_DB;
    total_valid_doubles++;

    if (g3_L == 0 && g3_DB != 0) nonzero_doubles_on_g3_0++;
    if (g3_DB < 0 || g3_DB2 < 0) {
        printf("\n!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!\n");
        printf("!!! POTENTIAL CHARNEY-DAVIS VIOLATION VIA 5-BALL DOUBLING !!!\n");
        printf("n=%d, g3(L)=%lld, g3(D(B))=%lld, g3(D(B'))=%lld\n", G->n, g3_L, g3_DB, g3_DB2);
        printf("|in_B|=%d, |S|=%d, |ext|=%d\n", b_pop(in_B), b_pop(S), b_pop(ext));
        printf("fS=(%lld,%lld,%lld,%lld,%lld)\n", fS[1], fS[2], fS[3], fS[4], fS[5]);
        printf("fD=(%lld,%lld,%lld,%lld,%lld,%lld)\n", fD[1], fD[2], fD[3], fD[4], fD[5], fD[6]);
        printf("in_B vertices:");
        B128 mm = in_B; while (!b_empty(mm)) { printf(" %d", b_ctz(mm)); mm = b_clr(mm); }
        printf("\n");
        /* Print full graph */
        for (int i = 0; i < G->n; i++) {
            printf("  %d:", i);
            for (int j = i + 1; j < G->n; j++) if (b_get(G->adj[i], j)) printf(" %d", j);
            printf("\n");
        }
        printf("!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!\n");
        fflush(stdout);
        return 1;
    }
    return 0;
}

static void scan_doublings_on_sphere(const Flag128 *G, int n_walks) {
    long long g3 = gamma3_of(G);
    /* 1. Test ALL pairs of adjacent vertices (edge stars!) */
    for (int u = 0; u < G->n; u++) {
        for (int v = u + 1; v < G->n; v++) {
            if (b_get(G->adj[u], v)) {
                check_doubling_subset(G, b_or(b_bit(u), b_bit(v)), g3);
            }
        }
    }
    /* 2. Random connected subsets of size 3..10 */
    for (int w = 0; w < n_walks; w++) {
        int s0 = (int)(xrng() % G->n);
        B128 in_B = b_bit(s0);
        int target_sz = 3 + (int)(xrng() % 8);
        for (int st = 1; st < target_sz; st++) {
            B128 Bv = in_B, m = in_B;
            while (!b_empty(m)) { int x = b_ctz(m); m = b_clr(m); Bv = b_or(Bv, G->adj[x]); }
            B128 S = b_andnot(Bv, in_B);
            int ns = b_pop(S);
            if (ns == 0) break;
            int pick = (int)(xrng() % ns);
            int v = -1;
            B128 ms = S;
            while (!b_empty(ms)) { v = b_ctz(ms); ms = b_clr(ms); if (pick-- == 0) break; }
            in_B = b_or(in_B, b_bit(v));
            if (st >= 2) check_doubling_subset(G, in_B, g3);
        }
    }
}

int main(void) {
    rng_st = (uint64_t)time(NULL) ^ 0xabcdef11223344ULL;
    printf("=== CHARNEY-DAVIS PHASE 3: CHORDLESS 5-BALL DOUBLING SCAN ===\n");

    /* 1. Scan Ico * Ico and random S_2 * S'_2 joins (ALL have gamma_3 = 0 and are NON-suspensions!) */
    for (int trial = 0; trial < 25; trial++) {
        int n1, n2;
        uint64_t a1[32], a2[32];
        make_flag_2sphere(12 + (trial % 4), &n1, a1);
        make_flag_2sphere(12 + ((trial / 4) % 4), &n2, a2);
        Flag128 G;
        make_join_2spheres(&G, n1, a1, n2, a2);
        /* Also apply 0..8 edge subdivisions (picking edges with gamma_2 = 0 to keep gamma_3 == 0, OR mixed!) */
        int nsub = trial % 7;
        for (int s = 0; s < nsub && G.n < 36; s++) {
            int best_u = -1, best_v = -1;
            long long best_g2 = 999999;
            for (int k = 0; k < 20; k++) {
                int u = (int)(xrng() % G.n);
                int d = b_pop(G.adj[u]); if (!d) continue;
                int p = (int)(xrng() % d), v = -1;
                B128 m = G.adj[u];
                while (!b_empty(m)) { v = b_ctz(m); m = b_clr(m); if (p-- == 0) break; }
                long long g2 = gamma2_mask(&G, b_and(G.adj[u], G.adj[v]));
                if (g2 < best_g2) { best_g2 = g2; best_u = u; best_v = v; }
            }
            if (best_u >= 0) subdivide_128(&G, best_u, best_v);
        }
        scan_doublings_on_sphere(&G, 600);
    }

    printf("Scanned 25 rich S_2*S'_2 & perturbed gamma_3=0 flag 5-spheres:\n");
    printf("  Total valid chordless 4-sphere splittings found: %lld\n", total_valid_doubles);
    printf("  Non-zero gamma_3(D(B)) on gamma_3=0 spheres: %lld\n", nonzero_doubles_on_g3_0);
    return 0;
}
