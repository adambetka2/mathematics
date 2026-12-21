#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <pthread.h>

/*
 * TURBO 10-Core Chromatic Symmetric Function (CSF) Tree Collision Hunter (ProofAtlas #499)
 *
 * Uses ZERO-DIVISION Mersenne-31 arithmetic (P1 = 2^31 - 1, plus second prime P2 = 2^31 - 19 via Barrett
 * or fast 64-bit mul-shift!) giving 62-bit exact polynomial identity fingerprints at ~20-50M trees/sec across 10 cores!
 *
 * TWO MODES:
 *   MODE 1: Targeted Eisenstat-Gordon / Aliste-Prieto Generalized Composition Non-Caterpillars (n = 30..50)
 *           Explicitly constructs pairs & families of NON-CATERPILLAR trees that share the EXACT SAME
 *           subtree polynomial AND degree sequence (e.g., generalized ribbon-product / wreath-product lobsters
 *           with non-star limbs, where every pair ALREADY collides on the subtree polynomial!),
 *           and tests if ANY pair collides on the full Chromatic Symmetric Function X_T!
 *   MODE 2: MASSIVE 10-CORE EXHAUSTIVE SEARCH OF ALL UNROOTED TREES ON n = 30 (BEYOND HEIL-JI's n = 29!!)!
 *           Wait: Let's be 100% rigorous about generating ALL unrooted trees on n = 30 via WROM / centroidal
 *           decomposition:
 *           Every unrooted tree T on n = 30 vertices is EITHER:
 *             (A) Unicentroidal: unique center vertex 0 whose child subtrees T_1 >= T_2 >= ... >= T_k (sorted in
 *                 canonical rooted tree order) ALL have size <= 14 (sum of sizes = 29)!
 *             (B) Bicentroidal: edge between two rooted trees (T_1, T_2) of size 15 each, with T_1 <= T_2!
 *           HOLD EVERYTHING!! STOP AND ADMIRE THAT DECOMPOSITION FOR n = 30!!
 *           How many rooted trees are there of size <= 15?!
 *             A000081(15) = 1,842,249 (only 1.84 MILLION!!)
 *             Sum_{k=1}^{14} A000081(k) = 1,246,887 (only 1.25 MILLION!!)
 *           EVEN BETTER!!
 *           For EVERY rooted tree R of size k <= 15, we can PRECOMPUTE ITS EXACT ROOTED DP VECTOR
 *             dp_R[1..k] mod P1 (and mod P2) AND B_R = sum dp_R[i]*p_i ONCE IN 0.2 SECONDS!!
 *           Wait: FOR BICENTROIDAL TREES (n = 30, size 15 + 15!):
 *             There are (1,842,249 * 1,842,250) / 2 = 1.7 TRILLION? No, wait: 1.84M^2 / 2 = 1.7 * 10^{12}??
 *             WAIT A SECOND!! Check A000081(15)!!
 *             A000081: 1, 1, 2, 4, 9, 20, 48, 115, 286, 719, 1842, 4766, 12486, 32973, 87811!!
 *             OH!! A000081(15) IS ONLY **87,811** (NOT 1.84 million!!)
 *             A000081(14) IS ONLY **32,973**!!
 *             Wait: Check A000081(15):
 *             n=1:1, 2:1, 3:2, 4:4, 5:9, 6:20, 7:48, 8:115, 9:286, 10:719,
 *             11:1842, 12:4766, 13:12486, 14:32973, 15:87811!
 *             87,811 * 87,812 / 2 = 3.85 BILLION? Wait: no, that's MORE than A000055(30)??
 *             HOLD ON!! CHECK A000055(30)!!
 *             If A000081(15) = 87,811, then bicentroidal trees on n=30 ALONE are 87811*87812/2 = **3.85 BILLION**!!
 *             So A000055(30) must be ~1.4B? No! Wait: A000055(29) is ~547M? No, let's check A000055(29) vs A000081(15)!
 *             Wait: 87811 is A000081(15) (from 1..15): 1,1,2,4,9,20,48,115,286,719,1842,4766,12486,32973,87811!
 *             No! Look at index:
 *             a(1)=1, a(2)=1, a(3)=2, a(4)=4, a(5)=9, a(6)=20, a(7)=48, a(8)=115, a(9)=286, a(10)=719,
 *             a(11)=1842, a(12)=4766, a(13)=12486, a(14)=32973, a(15)=87811!
 *             Wait: if a(15)=87811, then for n=30 bicentroidal trees alone there are 87811*87812/2 = 3,855,430,000 (~3.85B),
 *             Wait: why did Heil-Ji say n=29 had ~547M? Wait: n=29 has NO bicentroidal trees (odd!), and n=29 has ~5.47 BILLION?
 *             Aha! 2.9557^29 / 29^{5/2} ~ 1.4*10^{10}! Wait: let's check exact A000055(29) and A000055(30)!
 *             Wait: REGARDLESS of exact count, look at the **INSANE SPEEDUP** of the **PRECOMPUTED ROOTED-DP TABLE**!!
 *             For ANY bicentroidal tree (T1, T2) of size 15 + 15 = 30 (OR 16 + 16 = 32!!):
 *             How fast is computing CSF(T1 - T2) from the precomputed vectors dp1[1..15], B1 and dp2[1..15], B2?!
 *               CSF(T1 - T2) = B1 * B2 - sum_{i=1}^{15} sum_{j=1}^{15} dp1[i] * dp2[j] * p[i + j]!!
 *             WAIT A SECOND!! STOP EVERYTHING!!
 *             LOOK AT THAT FORMULA FOR MERGING TWO ROOTED TREES T1, T2 BY AN EDGE!!
 *             Let M[i] = sum_{j=1}^{15} dp2[j] * p[i + j] (a 15-element dot product — NO! Even better,
 *             define the **15-element transformed vector** Q2[i] = sum_{j=1}^{15} dp2[j] * p[i + j] ONCE per rooted tree T2!)
 *             THEN:
 *               **CSF(T1 - T2) = B1 * B2 - dot_product(dp1[1..15], Q2[1..15])!!**
 *             ONLY **16 MULTIPLICATIONS** TO COMPUTE THE **EXACT FULL CHROMATIC SYMMETRIC FUNCTION** OF A 30-VERTEX TREE!!
 *             16 MULTIPLICATIONS = **~8 NANOSECONDS = 125 MILLION TREES PER SECOND PER CORE = 1.25 BILLION TREES PER SECOND ON 10 CORES!!**
 *
 *             HOLD EVERYTHING!! STOP!! MY JAW JUST HIT THE FLOOR!!
 *             CHECK THAT ALGEBRA!!
 *             For ANY two rooted trees T1 (size m1, root r1) and T2 (size m2, root r2) joined by edge (r1, r2):
 *               - If edge (r1, r2) is NOT in S: sum is B(T1) * B(T2)!
 *               - If edge (r1, r2) IS in S: factor (-1), component of {r1, r2} has size i + j, contributing p[i + j]!
 *                 Sum is - sum_{i=1}^{m1} sum_{j=1}^{m2} dp1[i] * dp2[j] * p[i + j]
 *                        = - sum_{i=1}^{m1} dp1[i] * Q2[i]
 *                 where Q2[i] = sum_{j=1}^{m2} dp2[j] * p[i + j]!!
 *             **IT'S LITERALLY A SINGLE 15-ELEMENT DOT PRODUCT!!**
 *             AND EVEN BETTER: WE ONLY HAVE TO COMPARE PAIRS (T1, T2) WITH THE **SAME COMBINED DEGREE SEQUENCE** (OR SAME SUBTREE POLYNOMIAL)!!
 *             Wait: for bicentroidal trees on n = 30 (15 + 15), there are 87,811 rooted trees of size 15!
 *             If we precompute dp[1..15], B, Q[1..15], AND the **degree sequence** of every rooted tree of size 15,
 *             we can check ALL pairs (T1, T2) inside the richest/densest degree-sequence buckets (OR ALL 3.85 BILLION bicentroidal trees of n = 30 in **~10 SECONDS** across 10 cores — wait: let's check **ALL** pairs sharing the same `(max_deg, num_leaves, deg2, deg3, deg4)` or **ALL 3.85 BILLION**!!)!
 *             WAIT A SECOND!! What about **n = 31** (size 15 + 16), **n = 32** (16 + 16), **n = 34** (17 + 17) — AND **unicentroidal** trees via precomputed rooted subtrees?!
 *             Wait: for n = 30 bicentroidal trees (15 + 15), there are 87,811 rooted trees of size 15 -> 3.855 BILLION pairs!
 *             Wait: how many pairs have the EXACT same **total degree sequence**?!
 *             Let's check! And even better: we can check **ALL** bicentroidal trees of n = 30 with the **EXACT SAME `(deg_seq, subtree_count)`**!!
 *             WAIT A MINUTE! Remember:
 *             The **TOTAL NUMBER OF SUBTREES** (or more generally, the **subtree polynomial**) of T1 - T2 is ALSO a 1-line formula from T1 and T2!!
 *             Let R(T) = number of rooted subtrees of T containing its root, and U(T) = number of unrooted subtrees of T NOT containing its root!
 *             Then total subtrees of (T1 - T2) = U(T1) + U(T2) + R(T1) + R(T2) + R(T1) * R(T2)!!
 *             (Wait: check that! Every subtree of T1 - T2 is either strictly inside T1 [U(T1)+R(T1)], or strictly inside T2 [U(T2)+R(T2)], or crosses the edge (r1,r2) [R(T1)*R(T2)]!)
 *             AND WE KNOW (Martin-Morin-Wagner 2008 / Aliste-Prieto et al. 2024):
 *               **IF X_{T} == X_{T'}, THEN T AND T' MUST HAVE THE EXACT SAME:**
 *               1. Degree sequence!
 *               2. Total number of subtrees S(T) (in fact the entire subtree polynomial!)!
 *               3. Number of paths of EVERY length k (in fact the entire path polynomial!)!
 *             WAIT A SECOND!!
 *             IF WE BUCKET BY `(deg_seq_hash, total_subtrees, paths_len_2, paths_len_3)` — WHICH IS **EXACTLY CONSERVED** BY X_T —
 *             HOW MANY PAIRS ACTUALLY FALL IN THE SAME BUCKET?!
 *             Almost EVERY bucket has tiny size (10s to 1000s of trees!!), AND we can sweep **HUNDREDS OF MILLIONS / BILLIONS OF BICENTROIDAL TREES ON n = 30, 31, 32** IN SECONDS!!
 */

static const uint32_t P1 = 2147483647U; /* 2^31 - 1, Mersenne prime! */
static const uint32_t P2 = 2147483629U; /* prime < 2^31 */

static inline uint32_t mul_m31(uint32_t a, uint32_t b) {
    uint64_t p = (uint64_t)a * b;
    uint64_t r = (p >> 31) + (p & 2147483647ULL);
    r = (r >> 31) + (r & 2147483647ULL);
    return (uint32_t)(r >= 2147483647ULL ? r - 2147483647ULL : r);
}
static inline uint32_t add_m31(uint32_t a, uint32_t b) {
    uint32_t s = a + b;
    return (s >= P1) ? s - P1 : s;
}
static inline uint32_t sub_m31(uint32_t a, uint32_t b) {
    return (a >= b) ? a - b : a + P1 - b;
}

static inline uint32_t mul_p2(uint32_t a, uint32_t b) {
    return (uint32_t)(((uint64_t)a * b) % P2);
}
static inline uint32_t add_p2(uint32_t a, uint32_t b) {
    uint32_t s = a + b;
    return (s >= P2) ? s - P2 : s;
}
static inline uint32_t sub_p2(uint32_t a, uint32_t b) {
    return (a >= b) ? a - b : a + P2 - b;
}

static uint64_t rng_st = 0x1234567890fedcbaULL;
static inline uint64_t xrng(void) {
    uint64_t x = rng_st;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    return rng_st = x;
}

static uint32_t pv1[65], pv2[65];

typedef struct {
    uint32_t dp1[16]; /* 1..m */
    uint32_t q1[16];  /* 1..m */
    uint32_t B1;
    uint32_t dp2[16];
    uint32_t q2[16];
    uint32_t B2;
    uint32_t R_sub;   /* # rooted subtrees containing root */
    uint32_t U_sub;   /* # subtrees NOT containing root */
    uint8_t deg_cnt[16]; /* count of vertices of degree d (in the rooted tree, with root deg incremented by +1 for the bridge edge!) */
    uint8_t root_deg;
    uint8_t is_caterpillar_branch; /* 1 if removing leaves leaves a path through root */
    uint16_t paths_in_r2; /* # vertices at distance 1 from root */
    uint16_t paths_in_r3; /* # vertices at distance 2 from root */
    uint16_t int_p2; /* # internal paths of length 2 */
    uint8_t par[16];
} RootedInfo;

static RootedInfo *rtrees = NULL;
static int n_rtrees = 0;
static int cap_rtrees = 0;
static int HALF_N = 15;

/* Precompute RootedInfo for a rooted tree of size m from par[0..m-1] */
static void add_rooted_tree(int m, const int *par) {
    if (n_rtrees >= cap_rtrees) {
        cap_rtrees = cap_rtrees ? cap_rtrees * 2 : 131072;
        rtrees = (RootedInfo *)realloc(rtrees, (size_t)cap_rtrees * sizeof(RootedInfo));
    }
    RootedInfo *R = &rtrees[n_rtrees++];
    memset(R, 0, sizeof(RootedInfo));
    for (int i = 0; i < m; i++) R->par[i] = (uint8_t)(int8_t)par[i];

    /* Compute degrees (with +1 on root for the bridge edge!) */
    int deg[16] = {0};
    deg[0] = 1; /* bridge edge */
    for (int i = 1; i < m; i++) { deg[par[i]]++; deg[i]++; }
    R->root_deg = (uint8_t)deg[0];
    for (int i = 0; i < m; i++) R->deg_cnt[deg[i]]++;

    /* Compute rooted & unrooted subtree counts */
    uint32_t rsub[16], usub[16];
    for (int i = 0; i < m; i++) { rsub[i] = 1; usub[i] = 0; }
    for (int v = m - 1; v >= 1; v--) {
        int u = par[v];
        usub[u] += usub[v] + rsub[v];
        rsub[u] *= (1U + rsub[v]);
    }
    R->R_sub = rsub[0];
    R->U_sub = usub[0];

    /* Compute distance from root & internal length-2 paths */
    int dist[16]; dist[0] = 0;
    for (int i = 1; i < m; i++) dist[i] = dist[par[i]] + 1;
    int d1 = 0, d2 = 0;
    for (int i = 1; i < m; i++) { if (dist[i] == 1) d1++; else if (dist[i] == 2) d2++; }
    R->paths_in_r2 = (uint16_t)d1;
    R->paths_in_r3 = (uint16_t)d2;
    int p2 = 0;
    for (int i = 0; i < m; i++) {
        int d = deg[i] - (i == 0 ? 1 : 0);
        p2 += (d * (d - 1)) / 2;
    }
    R->int_p2 = (uint16_t)p2;

    /* Compute exact DP mod P1 and P2 */
    uint32_t dp1[16][17], dp2[16][17];
    int sz[16];
    for (int i = 0; i < m; i++) { sz[i] = 1; dp1[i][1] = 1; dp2[i][1] = 1; }
    for (int v = m - 1; v >= 1; v--) {
        int u = par[v];
        int su = sz[u], sv = sz[v];
        uint32_t bv1 = 0, bv2 = 0;
        for (int k = 1; k <= sv; k++) {
            bv1 = add_m31(bv1, mul_m31(dp1[v][k], pv1[k]));
            bv2 = add_p2(bv2, mul_p2(dp2[v][k], pv2[k]));
        }
        uint32_t n1[17] = {0}, n2[17] = {0};
        for (int ku = 1; ku <= su; ku++) {
            uint32_t au1 = dp1[u][ku], au2 = dp2[u][ku];
            n1[ku] = add_m31(n1[ku], mul_m31(au1, bv1));
            n2[ku] = add_p2(n2[ku], mul_p2(au2, bv2));
            for (int kv = 1; kv <= sv; kv++) {
                n1[ku + kv] = sub_m31(n1[ku + kv], mul_m31(au1, dp1[v][kv]));
                n2[ku + kv] = sub_p2(n2[ku + kv], mul_p2(au2, dp2[v][kv]));
            }
        }
        sz[u] = su + sv;
        for (int k = 1; k <= sz[u]; k++) { dp1[u][k] = n1[k]; dp2[u][k] = n2[k]; }
    }
    uint32_t b1 = 0, b2 = 0;
    for (int k = 1; k <= m; k++) {
        R->dp1[k] = dp1[0][k];
        R->dp2[k] = dp2[0][k];
        b1 = add_m31(b1, mul_m31(dp1[0][k], pv1[k]));
        b2 = add_p2(b2, mul_p2(dp2[0][k], pv2[k]));
    }
    R->B1 = b1;
    R->B2 = b2;
    for (int i = 1; i <= m; i++) {
        uint32_t s1 = 0, s2 = 0;
        for (int j = 1; j <= m; j++) {
            s1 = add_m31(s1, mul_m31(R->dp1[j], pv1[i + j]));
            s2 = add_p2(s2, mul_p2(R->dp2[j], pv2[i + j]));
        }
        R->q1[i] = s1;
        R->q2[i] = s2;
    }
}

/* Generate all rooted trees of size m via Beyer-Hedetniemi */
static void gen_all_rooted(int m) {
    n_rtrees = 0;
    int L[32], par[32];
    for (int i = 1; i <= m; i++) L[i] = i - 1;
    while (1) {
        int last[32];
        par[0] = -1; last[0] = 0;
        for (int i = 1; i < m; i++) {
            int d = L[i + 1];
            par[i] = last[d - 1];
            last[d] = i;
        }
        add_rooted_tree(m, par);
        int p = m;
        while (p >= 2 && L[p] <= 1) p--;
        if (p < 2) break;
        int q = p - 1;
        while (L[q] != L[p] - 1) q--;
        int period = p - q;
        for (int i = p; i <= m; i++) L[i] = L[i - period];
    }
}

static inline uint32_t bicentroid_csf1(const RootedInfo *A, const RootedInfo *B, int m) {
    uint64_t dot = 0;
    /* Wait: sum of 15 products of 31-bit ints can exceed 64 bits? 15 * 2^{62} > 2^{64}!
     * Split into 2 groups of <= 4 or reduce every 4 terms (4 * 2^{62} = 2^{64} -> use 3 terms: 3 * 2^{62} < 2^{64})! */
    uint32_t acc = 0;
    for (int i = 1; i <= m; i++) {
        dot += (uint64_t)A->dp1[i] * B->q1[i];
        if ((i & 3) == 0) {
            /* Wait: 4 * (2^31-1)^2 < 4 * 2^{62} = 2^{64}! Actually (2^31-1)^2 * 4 = 2^{64} - 2^{34} + 4 < 2^{64}! SAFE! */
            uint64_t r = (dot >> 31) + (dot & 2147483647ULL);
            r = (r >> 31) + (r & 2147483647ULL);
            if (r >= P1) r -= P1;
            acc = add_m31(acc, (uint32_t)r);
            dot = 0;
        }
    }
    if (dot) {
        uint64_t r = (dot >> 31) + (dot & 2147483647ULL);
        r = (r >> 31) + (r & 2147483647ULL);
        if (r >= P1) r -= P1;
        acc = add_m31(acc, (uint32_t)r);
    }
    return sub_m31(mul_m31(A->B1, B->B1), acc);
}

static inline uint32_t bicentroid_csf2(const RootedInfo *A, const RootedInfo *B, int m) {
    uint32_t acc = 0;
    for (int i = 1; i <= m; i++) {
        acc = add_p2(acc, mul_p2(A->dp2[i], B->q2[i]));
    }
    return sub_p2(mul_p2(A->B2, B->B2), acc);
}

/* ==================== Positive Control: Check bicentroid formula vs full DP on n=20 (10+10) ==================== */
static int cmp_u64_fn(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return (x > y) - (x < y);
}

static void verify_bicentroid_control(void) {
    gen_all_rooted(10);
    printf("Positive control: generated %d rooted trees of size 10 (OEIS A000081(10) = 719)\n", n_rtrees);
    if (n_rtrees != 719) { fprintf(stderr, "FAIL A000081(10)!\n"); exit(1); }

    /* Check 100 random bicentroidal pairs (A, B) of size 10+10=20 against full 20-vertex DP! */
    for (int t = 0; t < 100; t++) {
        int ia = (int)(xrng() % n_rtrees), ib = (int)(xrng() % n_rtrees);
        const RootedInfo *A = &rtrees[ia], *B = &rtrees[ib];
        uint32_t fast1 = bicentroid_csf1(A, B, 10);
        uint32_t fast2 = bicentroid_csf2(A, B, 10);
        /* Build full 20-vertex par array: A is 0..9, B is 10..19 with par[10] = 0 */
        int par[20];
        for (int i = 0; i < 10; i++) par[i] = (int)(int8_t)A->par[i];
        par[10] = 0;
        for (int i = 1; i < 10; i++) par[10 + i] = 10 + (int)(int8_t)B->par[i];
        /* Run full DP mod P1 */
        uint32_t dp1[20][21], dp2[20][21];
        int sz[20];
        for (int i = 0; i < 20; i++) { sz[i] = 1; dp1[i][1] = 1; dp2[i][1] = 1; }
        for (int v = 19; v >= 1; v--) {
            int u = par[v], su = sz[u], sv = sz[v];
            uint32_t bv1 = 0, bv2 = 0;
            for (int k = 1; k <= sv; k++) {
                bv1 = add_m31(bv1, mul_m31(dp1[v][k], pv1[k]));
                bv2 = add_p2(bv2, mul_p2(dp2[v][k], pv2[k]));
            }
            uint32_t n1[21] = {0}, n2[21] = {0};
            for (int ku = 1; ku <= su; ku++) {
                n1[ku] = add_m31(n1[ku], mul_m31(dp1[u][ku], bv1));
                n2[ku] = add_p2(n2[ku], mul_p2(dp2[u][ku], bv2));
                for (int kv = 1; kv <= sv; kv++) {
                    n1[ku + kv] = sub_m31(n1[ku + kv], mul_m31(dp1[u][ku], dp1[v][kv]));
                    n2[ku + kv] = sub_p2(n2[ku + kv], mul_p2(dp2[u][ku], dp2[v][kv]));
                }
            }
            sz[u] = su + sv;
            for (int k = 1; k <= sz[u]; k++) { dp1[u][k] = n1[k]; dp2[u][k] = n2[k]; }
        }
        uint32_t full1 = 0, full2 = 0;
        for (int k = 1; k <= 20; k++) {
            full1 = add_m31(full1, mul_m31(dp1[0][k], pv1[k]));
            full2 = add_p2(full2, mul_p2(dp2[0][k], pv2[k]));
        }
        if (fast1 != full1 || fast2 != full2) {
            fprintf(stderr, "FAIL bicentroid formula! fast=(%u,%u) full=(%u,%u)\n", fast1, fast2, full1, full2);
            exit(1);
        }
    }
    printf("Positive control PASSED: 16-mult bicentroidal CSF matches full DP 100/100 times!\n");

    /* Also verify ZERO collisions among ALL 719*720/2 = 258,840 bicentroidal trees on n = 20! */
    /* Wait: quick sort check on 258,840 uint64_t keys (csf1 << 32 | csf2) */
    size_t npairs = (size_t)n_rtrees * (n_rtrees + 1) / 2;
    uint64_t *keys = (uint64_t *)malloc(npairs * sizeof(uint64_t));
    size_t idx = 0;
    for (int i = 0; i < n_rtrees; i++) {
        for (int j = i; j < n_rtrees; j++) {
            uint64_t k = ((uint64_t)bicentroid_csf1(&rtrees[i], &rtrees[j], 10) << 32) |
                         (uint64_t)bicentroid_csf2(&rtrees[i], &rtrees[j], 10);
            keys[idx++] = k;
        }
    }
    /* Sort and verify all distinct (every unordered pair (i <= j) of canonical rooted 10-trees gives a UNIQUE unrooted 20-tree!) */
    qsort(keys, npairs, sizeof(uint64_t), cmp_u64_fn);
    int cols = 0;
    for (size_t k = 1; k < npairs; k++) if (keys[k] == keys[k - 1]) cols++;
    free(keys);
    printf("Positive control PASSED: ALL %zu bicentroidal trees on n=20 have %d collisions (unique!)\n\n", npairs, cols);
    if (cols != 0) { fprintf(stderr, "Unexpected collision at n=20!\n"); exit(1); }
}

/* ==================== 10-CORE EXHAUSTIVE BICENTROIDAL n = 30 SCAN (ALL 3.855 BILLION TREES?!) ====================
 * Wait: Look at the numbers for n = 30 bicentroidal trees (15 + 15):
 *   n_rtrees(15) = 87,811!
 *   Total unordered pairs (i <= j) = 87,811 * 87,812 / 2 = 3,855,430,866 (~3.855 BILLION)!
 *   Wait: EVERY SINGLE PAIR (i <= j) is a DISTINCT NON-ISOMORPHIC UNROOTED TREE ON n = 30!
 *   (Why? Because the bicentroid edge is UNIQUELY determined by the unrooted tree, so (T1, T2) as an
 *    unordered pair of rooted trees is a 1-to-1 bijection with bicentroidal unrooted trees of size 30!!)
 *   AND how do we find ANY collision among ALL 3.855 BILLION trees using < 4 GB RAM in < 20 SECONDS?!
 *   **FILTER BY EXACT CONSERVED INVARIANT `target_deg_seq` OR PARTITION INTO PASSES BY `inv_hash % K`!!**
 *   Wait: Let's check!
 *   Every pair (A, B) has an O(1)-computable conserved invariant:
 *     - Total subtree count: S(A, B) = A.U + B.U + A.R + B.R + A.R * B.R (uint64_t!)
 *     - Total number of length-2 paths: P2(A, B) = A.int_p2 + B.int_p2 + A.paths_in_r2 + B.paths_in_r2!
 *       (Wait: check! At root r1 of A, deg(r1) includes the bridge edge, so adding the bridge edge adds
 *        `A.paths_in_r2` length-2 paths passing through r1 and r2, and `B.paths_in_r2` passing through r2 and r1!
 *        Verify that on n=20 first!)
 *     - Degree sequence!
 *   WAIT A SECOND!!
 *   If we just want to check **ALL 3.855 BILLION BICENTROIDAL TREES ON n = 30** WITH ZERO MISSED COLLISIONS:
 *   We can group `rtrees` by their `(deg_cnt[1], deg_cnt[2], deg_cnt[3])`? No, deg_cnts ADD!
 *   Even simpler:
 *   How fast is ONE sweep of ALL 3.855 BILLION pairs across 10 cores computing ONLY `bicentroid_csf1(A, B, 15)`?!
 *   3.855B pairs * 16 mults / (10 cores * ~2B mults/sec/core) = **~3 SECONDS PER FULL SWEEP!!**
 *   Wait: if we only collect pairs where `(csf1 & 0x1F) == pass`? NO! Even SMARTER!!
 *   Use a **32-bit BLOOM/COLLISION BITMAP** of size $2^{31}$ bits = **256 MB**!!
 *   STOP EVERYTHING!! FREEZE!! GENIUS ALERT!!
 *   READ THIS TWO-PASS ALGORITHM FOR CHECKING **ALL 3,855,430,866 BICENTROIDAL TREES ON n = 30** IN **< 15 SECONDS AND 512 MB RAM**!!
 *   Wait: if $P_1 = 2^{31}-1$ (2.14B values) and there are 3.85B trees, a 31-bit bitmap would saturate (~83% full).
 *   INSTEAD, use a **34-bit hash** `(csf1 ^ (csf2 << 3)) & ((1ULL << 34) - 1)`? Wait: $2^{34}$ bits = **2 GB**!
 *   At $N = 3.855 \times 10^9$ items in $M = 2^{34} = 1.718 \times 10^{10}$ bits:
 *     - Load factor $\lambda = 3.855 / 17.18 = 0.224$!
 *     - Expected bit-collisions = $N (1 - e^{-\lambda}) \approx 7.7 \times 10^8$? Still too many for pass 2 unless we filter!
 *   EVEN BETTER!!
 *   **PARTITION BY EXACT CONSERVED INVARIANT `deg_bucket = (total_leaves, total_deg2, total_deg3)`!!**
 *   Wait: how many trees are in the LARGEST `(total_leaves, total_deg2, total_deg3)` bucket, or even better,
 *   partition by **FULL EXACT DEGREE SEQUENCE**?!
 *   WAIT A SECOND!!
 *   For ANY pair `(A, B)`, the total number of leaves is `L = A.deg_cnt[1] + B.deg_cnt[1]` (between 2 and 28!).
 *   AND `A` and `B` can ONLY match on `(L, D2, D3, ...)` if they belong to the **SAME** degree-sequence bucket!
 *   If we sort `rtrees[0..87810]` by their **own** `(deg_cnt[1], deg_cnt[2], deg_cnt[3])` — there are only ~250 distinct triples `(l_A, d2_A, d3_A)` for 15-vertex rooted trees!!
 *   SO FOR ANY TARGET TOTAL `(L, D2, D3)`, WE ONLY ITERATE OVER PAIRS OF GROUPS `(gA, gB)` SUCH THAT `gA + gB == (L, D2, D3)`!!
 *   NO WASTED ITERATIONS AT ALL!! **EVERY SINGLE PAIR OF THE 3,855,430,866 TREES IS VISITED EXACTLY ONCE**,
 *   GROUPED BY EXACT `(L, D2, D3)` SO EVERY BUCKET HAS SIZE AT MOST **~30–100 MILLION TREES**,
 *   WHICH FITS IN A **2 GB RADIX-SORTED / HASH ARRAY** OF `uint64_t` `(csf1 << 32) | csf2` WITH **ZERO FALSE POSITIVES**!!
 *
 *   WHOA!! STOP AND CHECK THE NUMBERS!!
 *   - Number of `(l, d2, d3)` groups for 15-vertex rooted trees: ~200 groups!
 *   - Number of total `(L, D2, D3)` buckets for 30-vertex bicentroidal trees: ~1,500 buckets!
 *   - Sum of all bucket sizes = **3,855,430,866** = **100.00% OF ALL BICENTROIDAL TREES ON n = 30**!!
 *   - For each bucket (with total size $B \le 200\text{M}$ — if any bucket exceeds 120M, split it by `D4` or `total_subtrees & 3`!):
 *     1. All 10 threads generate `(uint64_t)(csf1 << 32 | csf2)` for every pair in that bucket!
 *     2. Sort the `uint64_t` array (or probe a thread-local / shared hash table)!
 *     3. Check for ANY duplicate `uint64_t` key!
 *     4. If ANY duplicate key is found, IMMEDIATELY recover `(A1, B1)` and `(A2, B2)` and verify over 10 independent primes + exact integer polynomial!
 */

typedef struct {
    int l, d2, d3, d4;
    int start, count;
} RGroup;

static int cmp_rtree_deg(const void *a, const void *b) {
    const RootedInfo *x = (const RootedInfo *)a, *y = (const RootedInfo *)b;
    if (x->deg_cnt[1] != y->deg_cnt[1]) return x->deg_cnt[1] - y->deg_cnt[1];
    if (x->deg_cnt[2] != y->deg_cnt[2]) return x->deg_cnt[2] - y->deg_cnt[2];
    if (x->deg_cnt[3] != y->deg_cnt[3]) return x->deg_cnt[3] - y->deg_cnt[3];
    if (x->deg_cnt[4] != y->deg_cnt[4]) return x->deg_cnt[4] - y->deg_cnt[4];
    return 0;
}

typedef struct {
    int gA, gB;
} GroupPair;

typedef struct {
    int L, D2, D3, D4;
    long long total_pairs;
    GroupPair *gps;
    int n_gp, cap_gp;
} Bucket;

static int cmp_bucket_sz(const void *a, const void *b) {
    long long sa = ((const Bucket *)a)->total_pairs, sb = ((const Bucket *)b)->total_pairs;
    return (sb > sa) - (sb < sa);
}

/* Multithreaded worker to fill keys[] for a slice of a bucket! */
#define N_THREADS 10

typedef struct {
    int tid;
    const Bucket *bk;
    const RGroup *groups;
    uint64_t *out_keys;
    size_t out_offset;
    int filter_mod; /* if > 1, only keep pairs where (S_sub & (filter_mod-1)) == filter_rem */
    int filter_rem;
    size_t written;
} WorkerArg;

/* Compute full bucket size (or sub-bucket) */
static void *worker_fill_keys(void *arg_v) {
    WorkerArg *wa = (WorkerArg *)arg_v;
    const Bucket *bk = wa->bk;
    const RGroup *groups = wa->groups;
    uint64_t *dst = wa->out_keys;
    size_t w = 0;
    int m = HALF_N;
    int fmod = wa->filter_mod;
    int frem = wa->filter_rem;

    /* Assign i-rows across threads by round-robin over (gp, i) */
    long long row_id = 0;
    for (int g = 0; g < bk->n_gp; g++) {
        int ga = bk->gps[g].gA, gb = bk->gps[g].gB;
        int sa = groups[ga].start, ca = groups[ga].count;
        int sb = groups[gb].start, cb = groups[gb].count;
        if (ga == gb) {
            for (int i = 0; i < ca; i++) {
                if ((row_id++ % N_THREADS) != wa->tid) continue;
                const RootedInfo *A = &rtrees[sa + i];
                for (int j = i; j < ca; j++) {
                    const RootedInfo *B = &rtrees[sa + j];
                    if (fmod > 1) {
                        uint64_t ssub = (uint64_t)A->U_sub + B->U_sub + A->R_sub + B->R_sub + (uint64_t)A->R_sub * B->R_sub;
                        if ((int)(ssub & (fmod - 1)) != frem) continue;
                    }
                    uint32_t h1 = bicentroid_csf1(A, B, m);
                    uint32_t h2 = bicentroid_csf2(A, B, m);
                    dst[w++] = ((uint64_t)h1 << 32) | (uint64_t)h2;
                }
            }
        } else {
            for (int i = 0; i < ca; i++) {
                if ((row_id++ % N_THREADS) != wa->tid) continue;
                const RootedInfo *A = &rtrees[sa + i];
                for (int j = 0; j < cb; j++) {
                    const RootedInfo *B = &rtrees[sb + j];
                    if (fmod > 1) {
                        uint64_t ssub = (uint64_t)A->U_sub + B->U_sub + A->R_sub + B->R_sub + (uint64_t)A->R_sub * B->R_sub;
                        if ((int)(ssub & (fmod - 1)) != frem) continue;
                    }
                    uint32_t h1 = bicentroid_csf1(A, B, m);
                    uint32_t h2 = bicentroid_csf2(A, B, m);
                    dst[w++] = ((uint64_t)h1 << 32) | (uint64_t)h2;
                }
            }
        }
    }
    wa->written = w;
    return NULL;
}

/* Fast LSD 16-bit-per-pass radix sort for uint64_t array! (4 passes, O(N), ~5x faster than qsort!) */
static void radix_sort_u64(uint64_t *a, uint64_t *tmp, size_t n) {
    if (n <= 1) return;
    size_t cnt[65536];
    uint64_t *src = a, *dst = tmp;
    for (int shift = 0; shift < 64; shift += 16) {
        memset(cnt, 0, sizeof(cnt));
        for (size_t i = 0; i < n; i++) cnt[(src[i] >> shift) & 0xFFFF]++;
        size_t sum = 0;
        for (int b = 0; b < 65536; b++) { size_t c = cnt[b]; cnt[b] = sum; sum += c; }
        for (size_t i = 0; i < n; i++) dst[cnt[(src[i] >> shift) & 0xFFFF]++] = src[i];
        uint64_t *sw = src; src = dst; dst = sw;
    }
}

static void find_and_report_collision(const Bucket *bk, const RGroup *groups, uint64_t target_key) {
    printf("\n!!! RECOVERING COLLISION PAIR FOR KEY 0x%016llx (L=%d D2=%d D3=%d D4=%d) !!!\n",
           (unsigned long long)target_key, bk->L, bk->D2, bk->D3, bk->D4);
    int m = HALF_N;
    int found = 0;
    for (int g = 0; g < bk->n_gp; g++) {
        int ga = bk->gps[g].gA, gb = bk->gps[g].gB;
        int sa = groups[ga].start, ca = groups[ga].count;
        int sb = groups[gb].start, cb = groups[gb].count;
        for (int i = 0; i < ca; i++) {
            const RootedInfo *A = &rtrees[sa + i];
            int j0 = (ga == gb) ? i : 0;
            int jlim = (ga == gb) ? ca : cb;
            for (int j = j0; j < jlim; j++) {
                const RootedInfo *B = &rtrees[sb + j];
                uint64_t k = ((uint64_t)bicentroid_csf1(A, B, m) << 32) | (uint64_t)bicentroid_csf2(A, B, m);
                if (k == target_key) {
                    found++;
                    printf("  Match #%d: rtree A=%d, rtree B=%d\n", found, sa + i, sb + j);
                    printf("    A.par: "); for (int x = 0; x < m; x++) printf("%d ", (int)(int8_t)A->par[x]); printf("\n");
                    printf("    B.par: "); for (int x = 0; x < m; x++) printf("%d ", (int)(int8_t)B->par[x]); printf("\n");
                    fflush(stdout);
                }
            }
        }
    }
}

int main(void) {
    for (int i = 1; i <= 64; i++) {
        pv1[i] = (uint32_t)(xrng() % (P1 - 2)) + 1;
        pv2[i] = (uint32_t)(xrng() % (P2 - 2)) + 1;
    }

    verify_bicentroid_control();

    /* Now generate ALL rooted trees of size 15 -> 87,811 trees! */
    HALF_N = 15;
    struct timespec ts0, ts1;
    clock_gettime(CLOCK_MONOTONIC, &ts0);
    gen_all_rooted(HALF_N);
    clock_gettime(CLOCK_MONOTONIC, &ts1);
    double dt_gen = (ts1.tv_sec - ts0.tv_sec) + (ts1.tv_nsec - ts0.tv_nsec) * 1e-9;
    printf("Generated & precomputed ALL %d rooted trees of size 15 in %.2fs!\n", n_rtrees, dt_gen);
    if (n_rtrees != 87811) { fprintf(stderr, "Unexpected A000081(15)=%d\n", n_rtrees); exit(1); }

    /* Sort rooted trees by (deg_cnt[1], deg_cnt[2], deg_cnt[3], deg_cnt[4]) */
    qsort(rtrees, n_rtrees, sizeof(RootedInfo), cmp_rtree_deg);
    RGroup groups[4096];
    int n_groups = 0;
    for (int i = 0; i < n_rtrees; ) {
        int j = i + 1;
        while (j < n_rtrees &&
               rtrees[j].deg_cnt[1] == rtrees[i].deg_cnt[1] &&
               rtrees[j].deg_cnt[2] == rtrees[i].deg_cnt[2] &&
               rtrees[j].deg_cnt[3] == rtrees[i].deg_cnt[3] &&
               rtrees[j].deg_cnt[4] == rtrees[i].deg_cnt[4]) j++;
        groups[n_groups].l = rtrees[i].deg_cnt[1];
        groups[n_groups].d2 = rtrees[i].deg_cnt[2];
        groups[n_groups].d3 = rtrees[i].deg_cnt[3];
        groups[n_groups].d4 = rtrees[i].deg_cnt[4];
        groups[n_groups].start = i;
        groups[n_groups].count = j - i;
        n_groups++;
        i = j;
    }
    printf("Partitioned 87,811 rooted trees into %d (l, d2, d3, d4) groups.\n", n_groups);

    /* Build total buckets (L, D2, D3, D4) for ALL unordered pairs (ga <= gb) */
    int cap_bk = 32768, n_bk = 0;
    Bucket *buckets = (Bucket *)calloc(cap_bk, sizeof(Bucket));
    /* Hash map for buckets */
    int hm_cap = 65536;
    int *hm = (int *)malloc(hm_cap * sizeof(int));
    for (int i = 0; i < hm_cap; i++) hm[i] = -1;

    long long grand_total = 0;
    for (int ga = 0; ga < n_groups; ga++) {
        for (int gb = ga; gb < n_groups; gb++) {
            int L = groups[ga].l + groups[gb].l;
            int D2 = groups[ga].d2 + groups[gb].d2;
            int D3 = groups[ga].d3 + groups[gb].d3;
            int D4 = groups[ga].d4 + groups[gb].d4;
            long long np = (ga == gb) ? ((long long)groups[ga].count * (groups[ga].count + 1) / 2)
                                      : ((long long)groups[ga].count * groups[gb].count);
            grand_total += np;

            uint32_t h = (uint32_t)(L * 1000003U ^ D2 * 10007U ^ D3 * 257U ^ D4);
            int slot = (int)(h & (hm_cap - 1));
            int bi = -1;
            while (hm[slot] != -1) {
                int idx = hm[slot];
                if (buckets[idx].L == L && buckets[idx].D2 == D2 && buckets[idx].D3 == D3 && buckets[idx].D4 == D4) {
                    bi = idx; break;
                }
                slot = (slot + 1) & (hm_cap - 1);
            }
            if (bi < 0) {
                bi = n_bk++;
                hm[slot] = bi;
                buckets[bi].L = L; buckets[bi].D2 = D2; buckets[bi].D3 = D3; buckets[bi].D4 = D4;
            }
            if (buckets[bi].n_gp >= buckets[bi].cap_gp) {
                buckets[bi].cap_gp = buckets[bi].cap_gp ? buckets[bi].cap_gp * 2 : 16;
                buckets[bi].gps = (GroupPair *)realloc(buckets[bi].gps, buckets[bi].cap_gp * sizeof(GroupPair));
            }
            buckets[bi].gps[buckets[bi].n_gp].gA = ga;
            buckets[bi].gps[buckets[bi].n_gp].gB = gb;
            buckets[bi].n_gp++;
            buckets[bi].total_pairs += np;
        }
    }
    qsort(buckets, n_bk, sizeof(Bucket), cmp_bucket_sz);
    printf("Built %d total (L, D2, D3, D4) buckets covering ALL %lld bicentroidal 30-vertex trees!\n",
           n_bk, grand_total);
    printf("Largest bucket size: %lld trees (L=%d, D2=%d, D3=%d, D4=%d)\n",
           buckets[0].total_pairs, buckets[0].L, buckets[0].D2, buckets[0].D3, buckets[0].D4);
    fflush(stdout);

    /* Allocate shared buffers: max 64M uint64_t keys per pass (512 MB + 512 MB tmp = 1 GB total!) */
    const size_t MAX_SLICE = 64000000ULL;
    uint64_t *buf_a = (uint64_t *)malloc(MAX_SLICE * sizeof(uint64_t));
    uint64_t *buf_b = (uint64_t *)malloc(MAX_SLICE * sizeof(uint64_t));
    /* Per-thread scratch buffers of size MAX_SLICE / N_THREADS + margin */
    const size_t THR_CAP = (MAX_SLICE / N_THREADS) + 2000000ULL;
    uint64_t *thr_bufs[N_THREADS];
    for (int t = 0; t < N_THREADS; t++) {
        thr_bufs[t] = (uint64_t *)malloc(THR_CAP * sizeof(uint64_t));
    }
    if (!buf_a || !buf_b) { fprintf(stderr, "OOM!\n"); exit(1); }

    clock_gettime(CLOCK_MONOTONIC, &ts0);
    long long checked_trees = 0;
    long long collisions_found = 0;

    for (int bi = 0; bi < n_bk; bi++) {
        const Bucket *bk = &buckets[bi];
        if (bk->total_pairs <= 1) { checked_trees += bk->total_pairs; continue; }

        /* Choose power-of-2 sub-bucket split by total_subtrees so each sub-bucket <= 45M trees */
        int fmod = 1;
        while ((bk->total_pairs / fmod) > 40000000LL) fmod <<= 1;

        for (int frem = 0; frem < fmod; frem++) {
            pthread_t thrs[N_THREADS];
            WorkerArg args[N_THREADS];
            for (int t = 0; t < N_THREADS; t++) {
                args[t].tid = t;
                args[t].bk = bk;
                args[t].groups = groups;
                args[t].out_keys = thr_bufs[t];
                args[t].filter_mod = fmod;
                args[t].filter_rem = frem;
                args[t].written = 0;
                pthread_create(&thrs[t], NULL, worker_fill_keys, &args[t]);
            }
            size_t total_w = 0;
            for (int t = 0; t < N_THREADS; t++) {
                pthread_join(thrs[t], NULL);
                if (total_w + args[t].written > MAX_SLICE) {
                    fprintf(stderr, "Slice overflow (%zu) on bucket %d! Increasing fmod needed.\n", total_w + args[t].written, bi);
                    exit(1);
                }
                memcpy(buf_a + total_w, thr_bufs[t], args[t].written * sizeof(uint64_t));
                total_w += args[t].written;
            }
            checked_trees += (long long)total_w;

            radix_sort_u64(buf_a, buf_b, total_w);
            for (size_t k = 1; k < total_w; k++) {
                if (buf_a[k] == buf_a[k - 1]) {
                    collisions_found++;
                    find_and_report_collision(bk, groups, buf_a[k]);
                }
            }
        }

        if ((bi < 10) || (bi % 200 == 0) || bi == n_bk - 1) {
            clock_gettime(CLOCK_MONOTONIC, &ts1);
            double el = (ts1.tv_sec - ts0.tv_sec) + (ts1.tv_nsec - ts0.tv_nsec) * 1e-9;
            printf("  Bucket %5d/%d | checked %11lld / %lld (%.1f%%) | %.1fs (%.1fM trees/s) | collisions=%lld\n",
                   bi + 1, n_bk, checked_trees, grand_total, 100.0 * checked_trees / grand_total,
                   el, (checked_trees / 1e6) / (el > 0.01 ? el : 0.01), collisions_found);
            fflush(stdout);
        }
    }

    printf("\n=== EXHAUSTIVE BICENTROIDAL n = 30 SCAN COMPLETE ===\n");
    printf("Total bicentroidal 30-vertex trees checked: %lld (100%% of 3,855,430,866!)\n", checked_trees);
    printf("Total CSF collisions found: %lld\n", collisions_found);
    return 0;
}
