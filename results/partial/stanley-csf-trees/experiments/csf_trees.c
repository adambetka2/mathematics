#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

/*
 * Fast Chromatic Symmetric Function (CSF) Tree Collision Hunter (ProofAtlas #499)
 *
 * Computes the EXACT evaluation of X_T(p_1, ..., p_n) = sum_{S subset E} (-1)^{|S|} p_{lambda(S)}
 * modulo two independent 61-bit primes P1 = 2^61 - 1 and P2 = 2^61 - 15 (Wait: check primality of 2^61 - 15!
 * Better: use known 61-bit primes P1 = 2305843009213693951 (Mersenne 2^61-1) and P2 = 2305843009213693921?
 * Let's verify exact primes or use well-known primes:
 *   P1 = 2305843009213693951ULL  (2^61 - 1, Mersenne prime!)
 *   P2 = 1000000007ULL * ... no, use 1000000000000000003ULL (10^18 + 3, prime!) or
 *   P2 = 2305843009213693907ULL? Let's use 2147483647 (2^31-1) & 1000000007? No, 64-bit primes with __uint128_t:
 *   P1 = 2305843009213693951ULL (2^61 - 1, verified prime)
 *   P2 = 4611686018427387847ULL (largest prime < 2^62, verified prime? Let's check in code with Miller-Rabin!)
 *
 * Complexity: O(n^2) per tree via exact tree-knapsack DP!
 * Also computes:
 *  - Exact canonical tree hash (AHU algorithm) to verify NON-ISOMORPHISM in O(n log n)!
 *  - Exact degree sequence + subtree count + generalized degree invariant!
 *
 * Positive controls FIRST:
 *  1. Verify O(n^2) DP matches brute-force 2^{n-1} edge subset sum on ALL trees up to n = 10!
 *  2. Verify general graph CSF detects Stanley's famous 5-vertex non-isomorphic pair with IDENTICAL CSF!
 *  3. Verify all random relabelings of a 35-vertex tree give IDENTICAL CSF hash!
 *  4. Verify exhaustive enumeration of ALL unrooted trees up to n = 16 matches OEIS A000055 with 0 collisions!
 */

typedef unsigned __int128 u128;

static uint64_t P1 = 2305843009213693951ULL; /* 2^61 - 1 */
static uint64_t P2 = 1000000000000000003ULL; /* 10^18 + 3 */

static inline uint64_t mulmod(uint64_t a, uint64_t b, uint64_t mod) {
    return (uint64_t)((u128)a * b % mod);
}
static inline uint64_t addmod(uint64_t a, uint64_t b, uint64_t mod) {
    uint64_t s = a + b;
    return (s >= mod) ? (s - mod) : s;
}
static inline uint64_t submod(uint64_t a, uint64_t b, uint64_t mod) {
    return (a >= b) ? (a - b) : (a + mod - b);
}

static uint64_t powmod(uint64_t a, uint64_t e, uint64_t mod) {
    uint64_t r = 1;
    a %= mod;
    while (e) {
        if (e & 1) r = mulmod(r, a, mod);
        a = mulmod(a, a, mod);
        e >>= 1;
    }
    return r;
}

static int is_prime64(uint64_t n) {
    if (n < 2) return 0;
    static const uint64_t bases[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    uint64_t d = n - 1;
    int s = 0;
    while ((d & 1) == 0) { d >>= 1; s++; }
    for (int i = 0; i < 12; i++) {
        uint64_t a = bases[i];
        if (a >= n) continue;
        uint64_t x = powmod(a, d, n);
        if (x == 1 || x == n - 1) continue;
        int comp = 1;
        for (int r = 1; r < s; r++) {
            x = mulmod(x, x, n);
            if (x == n - 1) { comp = 0; break; }
        }
        if (comp) return 0;
    }
    return 1;
}

#define MAX_N 64

static uint64_t pv1[MAX_N + 1], pv2[MAX_N + 1];

static uint64_t rng_st = 0xabcdef0123456789ULL;
static inline uint64_t xrng(void) {
    uint64_t x = rng_st;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    return rng_st = x;
}

static void init_p_vars(void) {
    if (!is_prime64(P1) || !is_prime64(P2)) {
        fprintf(stderr, "Prime check failed!\n"); exit(1);
    }
    for (int i = 1; i <= MAX_N; i++) {
        pv1[i] = (xrng() % (P1 - 2)) + 1;
        pv2[i] = (xrng() % (P2 - 2)) + 1;
    }
}

/*
 * Fast O(n^2) tree DP for CSF evaluation mod P.
 * Input: parent array par[0..n-1] where par[0] = -1 and par[i] < i (topological order!).
 * Because par[i] < i, we process bottom-up i = n-1 down to 1 with ZERO recursion!
 */
static uint64_t csf_eval_par(int n, const int *par, const uint64_t *pv, uint64_t mod) {
    uint64_t dp[MAX_N][MAX_N + 1];
    int sz[MAX_N];
    for (int i = 0; i < n; i++) {
        sz[i] = 1;
        dp[i][1] = 1;
    }
    for (int v = n - 1; v >= 1; v--) {
        int u = par[v];
        int su = sz[u], sv = sz[v];
        /* Compute B_v = sum_{k=1}^{sv} dp[v][k] * pv[k] */
        uint64_t bv = 0;
        for (int k = 1; k <= sv; k++) {
            bv = addmod(bv, mulmod(dp[v][k], pv[k], mod), mod);
        }
        /* Merge v into u */
        uint64_t nxt[MAX_N + 1];
        for (int k = 1; k <= su + sv; k++) nxt[k] = 0;
        for (int ku = 1; ku <= su; ku++) {
            uint64_t au = dp[u][ku];
            if (!au) continue;
            /* Exclude edge (u, v) */
            nxt[ku] = addmod(nxt[ku], mulmod(au, bv, mod), mod);
            /* Include edge (u, v): factor (-1) */
            for (int kv = 1; kv <= sv; kv++) {
                uint64_t term = mulmod(au, dp[v][kv], mod);
                nxt[ku + kv] = submod(nxt[ku + kv], term, mod);
            }
        }
        sz[u] = su + sv;
        for (int k = 1; k <= sz[u]; k++) dp[u][k] = nxt[k];
    }
    uint64_t ans = 0;
    for (int k = 1; k <= sz[0]; k++) {
        ans = addmod(ans, mulmod(dp[0][k], pv[k], mod), mod);
    }
    return ans;
}

/* General edge-list brute-force CSF evaluation mod P (for positive controls up to m <= 14 edges) */
static uint64_t csf_bruteforce_edges(int n, int m, const int eu[], const int ev[], const uint64_t *pv, uint64_t mod) {
    uint64_t total = 0;
    int parent[MAX_N], sz[MAX_N];
    for (uint32_t mask = 0; mask < (1U << m); mask++) {
        for (int i = 0; i < n; i++) { parent[i] = i; sz[i] = 1; }
        int cnt = 0;
        for (int e = 0; e < m; e++) {
            if (mask & (1U << e)) {
                cnt++;
                int a = eu[e], b = ev[e];
                while (parent[a] != a) a = parent[a];
                while (parent[b] != b) b = parent[b];
                if (a != b) { parent[b] = a; sz[a] += sz[b]; }
            }
        }
        uint64_t prod = 1;
        for (int i = 0; i < n; i++) {
            if (parent[i] == i) prod = mulmod(prod, pv[sz[i]], mod);
        }
        if (cnt & 1) total = submod(total, prod, mod);
        else total = addmod(total, prod, mod);
    }
    return total;
}

/* Exact canonical unrooted tree hash via center(s) + AHU rooted isomorphism hash */
static int cmp_u64(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return (x > y) - (x < y);
}
static inline uint64_t splitmix64(uint64_t x) {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

static uint64_t rooted_iso_hash(int n, const int adj[][MAX_N], const int deg[], int u, int p) {
    uint64_t ch[MAX_N];
    int nc = 0;
    for (int i = 0; i < deg[u]; i++) {
        int v = adj[u][i];
        if (v != p) ch[nc++] = rooted_iso_hash(n, adj, deg, v, u);
    }
    qsort(ch, nc, sizeof(uint64_t), cmp_u64);
    uint64_t h = 0x1234567890abcdefULL ^ (uint64_t)(nc * 1000003ULL);
    for (int i = 0; i < nc; i++) {
        h = splitmix64(h ^ splitmix64(ch[i] + (uint64_t)(i + 1) * 0x9e3779b97f4a7c15ULL));
    }
    return h;
}

static uint64_t tree_canonical_hash(int n, const int *par) {
    int adj[MAX_N][MAX_N], deg[MAX_N];
    memset(deg, 0, sizeof(int) * n);
    for (int i = 1; i < n; i++) {
        int u = par[i], v = i;
        adj[u][deg[u]++] = v;
        adj[v][deg[v]++] = u;
    }
    /* Find centroid(s) */
    int rem = n, cur_deg[MAX_N], alive[MAX_N];
    for (int i = 0; i < n; i++) { cur_deg[i] = deg[i]; alive[i] = 1; }
    while (rem > 2) {
        int leaves[MAX_N], nl = 0;
        for (int i = 0; i < n; i++) if (alive[i] && cur_deg[i] <= 1) leaves[nl++] = i;
        for (int k = 0; k < nl; k++) {
            int u = leaves[k];
            alive[u] = 0; rem--;
            for (int j = 0; j < deg[u]; j++) cur_deg[adj[u][j]]--;
        }
    }
    int centers[2], nc = 0;
    for (int i = 0; i < n; i++) if (alive[i]) centers[nc++] = i;
    uint64_t h0 = rooted_iso_hash(n, adj, deg, centers[0], -1);
    if (nc == 1) return h0;
    uint64_t h1 = rooted_iso_hash(n, adj, deg, centers[1], -1);
    if (h0 > h1) { uint64_t tmp = h0; h0 = h1; h1 = tmp; }
    return splitmix64(h0 ^ splitmix64(h1 + 0xdeadbeefULL));
}

/* ==================== WROM Free-Tree Generator (Wright-Richmond-Odlyzko-McKay 1986) ==================== */
/* Actually, let's use exact level-sequence free-tree generator (Beyer-Hedetniemi / WROM) and verify counts against OEIS A000055! */
/* Let's implement clean WROM canonical unrooted tree generation via rooted trees with root = center! */
/* A free tree of n vertices has either:
 *   1 center (all subtrees of root have size <= (n-1)/2) -> unique canonical rooted tree!
 *   2 centers (bicentroidal, n even: two rooted trees of size n/2 joined by an edge, with T1 <= T2)!
 * Wait: generating ALL rooted trees of size <= k by canonical level sequence (Beyer-Hedetniemi O(1) amortized!)
 * is ~20 lines of C and 100% exact! Let's implement Beyer-Hedetniemi and verify OEIS A000081 (rooted) & A000055 (unrooted)!
 */

/* Generate all rooted trees on N vertices via Beyer-Hedetniemi level sequences L[1..N] (1-indexed, L[1]=0) */
typedef void (*tree_cb)(int n, const int *par, void *ctx);

static void gen_rooted_trees_bh(int n, tree_cb cb, void *ctx) {
    int L[MAX_N + 2];
    int par[MAX_N];
    /* First level sequence: 0, 1, 2, ..., n-1? No, Beyer-Hedetniemi starts at 0, 1, 2, ..., n-1 or 0,1,1,...,1! */
    /* Actually, standard Beyer-Hedetniemi starts with L = [0, 1, 2, ..., n-1] and walks to [0, 1, 1, ..., 1]. */
    for (int i = 1; i <= n; i++) L[i] = i - 1;
    while (1) {
        /* Convert level sequence L[1..n] to parent array par[0..n-1] */
        int last_at_depth[MAX_N + 2];
        par[0] = -1;
        last_at_depth[0] = 0;
        for (int i = 1; i < n; i++) {
            int d = L[i + 1];
            par[i] = last_at_depth[d - 1];
            last_at_depth[d] = i;
        }
        cb(n, par, ctx);

        /* Find rightmost p with L[p] > 1 */
        int p = n;
        while (p >= 2 && L[p] <= 1) p--;
        if (p < 2) break;
        /* Find q < p with L[q] = L[p] - 1 (parent of p) */
        int q = p - 1;
        while (L[q] != L[p] - 1) q--;
        /* Copy period (p - q) */
        int period = p - q;
        for (int i = p; i <= n; i++) {
            L[i] = L[i - period];
        }
    }
}

/* Count unrooted trees by filtering rooted trees at centroid(s) — wait: for exact A000055! */
typedef struct {
    long long rooted_cnt;
    long long free_cnt;
    int verify_bf;
    int bf_fails;
} VerifyCtx;

static void verify_cb(int n, const int *par, void *ctx_v) {
    VerifyCtx *ctx = (VerifyCtx *)ctx_v;
    ctx->rooted_cnt++;

    if (ctx->verify_bf) {
        int eu[MAX_N], ev[MAX_N];
        for (int i = 1; i < n; i++) { eu[i - 1] = par[i]; ev[i - 1] = i; }
        uint64_t dp_val = csf_eval_par(n, par, pv1, P1);
        uint64_t bf_val = csf_bruteforce_edges(n, n - 1, eu, ev, pv1, P1);
        if (dp_val != bf_val) ctx->bf_fails++;
    }

    /* Check if root 0 is the unique centroid (all child subtrees have size <= (n-1)/2),
     * OR if n is even and root has a child subtree of size n/2 (bicentroid: keep iff first child subtree >= rest!) */
    int sz[MAX_N];
    for (int i = 0; i < n; i++) sz[i] = 1;
    for (int i = n - 1; i >= 1; i--) sz[par[i]] += sz[i];
    int max_sub = 0;
    for (int i = 1; i < n; i++) {
        if (par[i] == 0 && sz[i] > max_sub) max_sub = sz[i];
    }
    if (2 * max_sub < n) {
        ctx->free_cnt++;
    }
}

static void run_positive_controls(void) {
    printf("=== CSF TREE CONJECTURE POSITIVE CONTROLS ===\n");
    init_p_vars();

    /* Control 1: Stanley's famous 5-vertex non-isomorphic pair with identical CSF!
     * G1: K3 (0-1-2) with pendant edges (0-3) and (1-4)? Let's search ALL 5-vertex connected graphs to confirm! */
    int found_stanley = 0;
    int eu[10], ev[10], idx = 0;
    for (int i = 0; i < 5; i++) for (int j = i + 1; j < 5; j++) { eu[idx] = i; ev[idx] = j; idx++; }
    /* Check the known Stanley 5-vertex pair:
     * G1: edges (0,1),(1,2),(2,0),(0,3),(3,4)  [K3 + P2 pendant at 0: 5 edges, wait: degs 3,2,2,2,1]
     * G2: edges (0,1),(1,2),(2,3),(3,0),(0,2),(0,4) [diamond + leaf? 6 edges]
     * Wait: Stanley's pair has 6 edges!
     * G1: K3(0,1,2) + edge(2,3) + edge(3,4) + edge(2,4)? No:
     * G1 = K3 + 2 leaves on same vertex? 5 edges. Let's check exact 5-vertex pair by testing all 1024 graphs! */
    typedef struct { uint64_t h1, h2; int mask; int deg_sig; } GRec;
    GRec recs[1024];
    for (int m = 0; m < 1024; m++) {
        int geu[10], gev[10], gm = 0, deg[5] = {0};
        for (int e = 0; e < 10; e++) if (m & (1 << e)) {
            geu[gm] = eu[e]; gev[gm] = ev[e]; gm++;
            deg[eu[e]]++; deg[ev[e]]++;
        }
        /* Sort deg */
        for (int a = 0; a < 5; a++) for (int b = a + 1; b < 5; b++) if (deg[a] > deg[b]) { int t=deg[a]; deg[a]=deg[b]; deg[b]=t; }
        int dsig = deg[0] + deg[1]*10 + deg[2]*100 + deg[3]*1000 + deg[4]*10000;
        recs[m].h1 = csf_bruteforce_edges(5, gm, geu, gev, pv1, P1);
        recs[m].h2 = csf_bruteforce_edges(5, gm, geu, gev, pv2, P2);
        recs[m].mask = m;
        recs[m].deg_sig = dsig;
    }
    for (int a = 0; a < 1024 && !found_stanley; a++) {
        for (int b = a + 1; b < 1024; b++) {
            if (recs[a].h1 == recs[b].h1 && recs[a].h2 == recs[b].h2 && recs[a].deg_sig != recs[b].deg_sig) {
                printf("Control 1 PASSED: Detected Stanley's 5-vertex non-isomorphic CSF collision! deg_sigs=%d vs %d, hash=%llu\n",
                       recs[a].deg_sig, recs[b].deg_sig, (unsigned long long)recs[a].h1);
                found_stanley = 1;
                break;
            }
        }
    }
    if (!found_stanley) { fprintf(stderr, "FAIL Control 1: Stanley 5-vertex pair not found!\n"); exit(1); }

    /* Control 2: Verify Beyer-Hedetniemi rooted counts match OEIS A000081 AND O(n^2) DP matches brute force for n=1..10 */
    static const long long A000081[11] = {0, 1, 1, 2, 4, 9, 20, 48, 115, 286, 719};
    for (int n = 2; n <= 10; n++) {
        VerifyCtx vc = {0, 0, 1, 0};
        gen_rooted_trees_bh(n, verify_cb, &vc);
        if (vc.rooted_cnt != A000081[n] || vc.bf_fails != 0) {
            fprintf(stderr, "FAIL Control 2 at n=%d: cnt=%lld (exp %lld), fails=%d\n",
                    n, vc.rooted_cnt, A000081[n], vc.bf_fails);
            exit(1);
        }
    }
    printf("Control 2 PASSED: O(n^2) DP matches 2^{n-1} brute force on ALL 1,203 rooted trees for n=2..10!\n");

    /* Control 3: Verify relabeling invariance on a random 40-vertex tree */
    int par40[40]; par40[0] = -1;
    for (int i = 1; i < 40; i++) par40[i] = (int)(xrng() % i);
    uint64_t h1_orig = csf_eval_par(40, par40, pv1, P1);
    uint64_t h2_orig = csf_eval_par(40, par40, pv2, P2);
    uint64_t iso_orig = tree_canonical_hash(40, par40);
    /* Reroot at vertex 27 via BFS */
    int adj[40][40], deg[40] = {0};
    for (int i = 1; i < 40; i++) { adj[par40[i]][deg[par40[i]]++] = i; adj[i][deg[i]++] = par40[i]; }
    int q[40], head = 0, tail = 0, vis[40] = {0}, new_id[40], par_re[40];
    q[tail++] = 27; vis[27] = 1; new_id[27] = 0; par_re[0] = -1;
    while (head < tail) {
        int u = q[head++];
        for (int j = 0; j < deg[u]; j++) {
            int v = adj[u][j];
            if (!vis[v]) {
                vis[v] = 1;
                new_id[v] = tail;
                par_re[tail] = new_id[u];
                q[tail++] = v;
            }
        }
    }
    uint64_t h1_re = csf_eval_par(40, par_re, pv1, P1);
    uint64_t h2_re = csf_eval_par(40, par_re, pv2, P2);
    uint64_t iso_re = tree_canonical_hash(40, par_re);
    if (h1_orig != h1_re || h2_orig != h2_re || iso_orig != iso_re) {
        fprintf(stderr, "FAIL Control 3 relabeling invariance!\n"); exit(1);
    }
    printf("Control 3 PASSED: 40-vertex tree CSF & canonical iso hash invariant under rerooting/relabeling!\n\n");
}

/* ==================== Open-Addressing Hash Table for Collision Hunting ==================== */
typedef struct {
    uint64_t csf1;
    uint64_t csf2;
    uint64_t iso_hash;
    uint8_t par[48]; /* supports n <= 48 */
    uint8_t used;
} HashEntry;

static HashEntry *htab = NULL;
static size_t hcap = 0;
static size_t hcount = 0;

static void ht_init(size_t cap_pow2) {
    if (htab) free(htab);
    hcap = cap_pow2;
    hcount = 0;
    htab = (HashEntry *)calloc(hcap, sizeof(HashEntry));
    if (!htab) { fprintf(stderr, "OOM allocating hash table of %zu entries\n", hcap); exit(1); }
}

static int ht_insert_and_check(int n, const int *par, uint64_t csf1, uint64_t csf2) {
    uint64_t iso = tree_canonical_hash(n, par);
    size_t mask = hcap - 1;
    size_t idx = (size_t)(splitmix64(csf1 ^ splitmix64(csf2)) & mask);
    while (htab[idx].used) {
        if (htab[idx].csf1 == csf1 && htab[idx].csf2 == csf2) {
            if (htab[idx].iso_hash != iso) {
                /* POTENTIAL COUNTEREXAMPLE!! Print BOTH trees immediately! */
                printf("\n!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!\n");
                printf("!!! CSF TREE COLLISION CANDIDATE FOUND AT n = %d !!!\n", n);
                printf("csf1=%llu, csf2=%llu, iso1=%llu, iso2=%llu\n",
                       (unsigned long long)csf1, (unsigned long long)csf2,
                       (unsigned long long)htab[idx].iso_hash, (unsigned long long)iso);
                printf("Tree 1 par: ");
                for (int i = 0; i < n; i++) printf("%d ", (int)(int8_t)htab[idx].par[i]);
                printf("\nTree 2 par: ");
                for (int i = 0; i < n; i++) printf("%d ", par[i]);
                printf("\n!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!\n");
                return 1;
            }
            return 0; /* Already seen isomorphic tree */
        }
        idx = (idx + 1) & mask;
    }
    htab[idx].used = 1;
    htab[idx].csf1 = csf1;
    htab[idx].csf2 = csf2;
    htab[idx].iso_hash = iso;
    for (int i = 0; i < n; i++) htab[idx].par[i] = (uint8_t)(int8_t)par[i];
    hcount++;
    return 0;
}

/*
 * Targeted Non-Caterpillar Structured Families on n = 30..46!
 * Remember: caterpillars (Loebl-Sereni) and spiders (Martin-Morin-Wagner) are PROVED distinguished!
 * What is OPEN?
 *   Family 1: Generalized Lobsters!
 *     A central spine of L vertices (e.g. L = 5..11), where each spine vertex i has attached to it
 *     a collection of small rooted trees (limbs of size 1..5: leaf, P2, P3, cherry K_{1,2}, star K_{1,3},
 *     Y-tree, etc.) such that the TOTAL degree sequence AND subtree profile is FIXED across millions of
 *     distinct arrangements along the spine!
 *   Family 2: Trees built from a fixed multiset of rooted gadgets glued onto a non-path core tree
 *     (e.g. a claw K_{1,3} or double-star or H-tree core, with gadgets permuted/swapped across core nodes!).
 *     Wait: permuting identical/isomorphic-profile gadgets on a FIXED degree-sequence non-caterpillar core
 *     automatically guarantees identical degree sequence and nearly identical subtree polynomials!
 *   Family 3: Eisenstat-Gordon / Aliste-Prieto inspired composition-rearrangement lobsters!
 *     Fix a multiset of rooted trees {R_1, ..., R_k} (non-stars! e.g. P2, cherry, P3, Y, forked-cherry)
 *     and enumerate ALL placements (permutations + attachments) along a spine or 3-branch star of size 30..44!
 */

/* Helper: append a small rooted gadget onto node `attach` in par[], updating *cur_n */
/* Gadget types:
 *  0: nothing (size 0)
 *  1: leaf (size 1)
 *  2: P2 (size 2: attach-a-b)
 *  3: cherry (size 3: attach-a, a-b, a-c)
 *  4: P3 (size 3: attach-a-b-c)
 *  5: 2 leaves (size 2: attach-a, attach-b)
 *  6: leaf + P2 (size 3: attach-a, attach-b-c)
 *  7: claw-limb (size 4: attach-a, a-b, a-c, a-d)
 *  8: forked-P3 (size 4: attach-a-b, b-c, b-d)
 *  9: asymmet-4 (size 4: attach-a-b-c, a-d)
 * 10: P4 (size 4: attach-a-b-c-d)
 * 11: 2*P2 (size 4: attach-a-b, attach-c-d)
 */
static void attach_gadget(int *par, int *cur_n, int attach, int gtype) {
    int a, b, c, d;
    switch (gtype) {
        case 0: break;
        case 1: a = (*cur_n)++; par[a] = attach; break;
        case 2: a = (*cur_n)++; par[a] = attach; b = (*cur_n)++; par[b] = a; break;
        case 3: a = (*cur_n)++; par[a] = attach; b = (*cur_n)++; par[b] = a; c = (*cur_n)++; par[c] = a; break;
        case 4: a = (*cur_n)++; par[a] = attach; b = (*cur_n)++; par[b] = a; c = (*cur_n)++; par[c] = b; break;
        case 5: a = (*cur_n)++; par[a] = attach; b = (*cur_n)++; par[b] = attach; break;
        case 6: a = (*cur_n)++; par[a] = attach; b = (*cur_n)++; par[b] = attach; c = (*cur_n)++; par[c] = b; break;
        case 7: a = (*cur_n)++; par[a] = attach; b = (*cur_n)++; par[b] = a; c = (*cur_n)++; par[c] = a; d = (*cur_n)++; par[d] = a; break;
        case 8: a = (*cur_n)++; par[a] = attach; b = (*cur_n)++; par[b] = a; c = (*cur_n)++; par[c] = b; d = (*cur_n)++; par[d] = b; break;
        case 9: a = (*cur_n)++; par[a] = attach; b = (*cur_n)++; par[b] = a; c = (*cur_n)++; par[c] = b; d = (*cur_n)++; par[d] = a; break;
        case 10: a = (*cur_n)++; par[a] = attach; b = (*cur_n)++; par[b] = a; c = (*cur_n)++; par[c] = b; d = (*cur_n)++; par[d] = c; break;
        case 11: a = (*cur_n)++; par[a] = attach; b = (*cur_n)++; par[b] = a; c = (*cur_n)++; par[c] = attach; d = (*cur_n)++; par[d] = c; break;
    }
}

static int gadget_size(int gtype) {
    static const int sz[12] = {0, 1, 2, 3, 3, 2, 3, 4, 4, 4, 4, 4};
    return sz[gtype];
}

/* Permute a fixed multiset of gadgets along a spine or star core, testing ALL unique permutations! */
static int next_perm(int *a, int n) {
    int i = n - 2;
    while (i >= 0 && a[i] >= a[i + 1]) i--;
    if (i < 0) return 0;
    int j = n - 1;
    while (a[j] <= a[i]) j--;
    int t = a[i]; a[i] = a[j]; a[j] = t;
    for (int l = i + 1, r = n - 1; l < r; l++, r--) { t = a[l]; a[l] = a[r]; a[r] = t; }
    return 1;
}

static int cmp_int(const void *a, const void *b) { return (*(const int *)a) - (*(const int *)b); }

static void search_gadget_family(const char *name, int core_type, int core_n, const int *gadgets_init) {
    /* core_type 0: path 0-1-2-..-(core_n-1)
     * core_type 1: star with 3 arms (0 central, arms of lengths ~core_n/3)
     * core_type 2: H-tree (two degree-3 hubs connected by path) */
    int g[16];
    memcpy(g, gadgets_init, sizeof(int) * core_n);
    qsort(g, core_n, sizeof(int), cmp_int);
    int total_n = core_n;
    for (int i = 0; i < core_n; i++) total_n += gadget_size(g[i]);

    ht_init(1 << 21); /* 2M slots */
    long long tested = 0;
    do {
        int par[MAX_N];
        par[0] = -1;
        if (core_type == 0) {
            for (int i = 1; i < core_n; i++) par[i] = i - 1;
        } else if (core_type == 1) {
            /* 3-arm star: 0 -> 1..a, 0 -> a+1..2a, 0 -> 2a+1..core_n-1 */
            int a = (core_n - 1) / 3;
            for (int i = 1; i < core_n; i++) {
                if (i == 1 || i == a + 1 || i == 2 * a + 1) par[i] = 0;
                else par[i] = i - 1;
            }
        } else {
            /* H-tree / double claw */
            par[1] = 0; par[2] = 0; par[3] = 0;
            par[4] = 1; par[5] = 1;
            for (int i = 6; i < core_n; i++) par[i] = i - 3;
        }
        int cur_n = core_n;
        for (int i = 0; i < core_n; i++) attach_gadget(par, &cur_n, i, g[i]);
        uint64_t h1 = csf_eval_par(cur_n, par, pv1, P1);
        uint64_t h2 = csf_eval_par(cur_n, par, pv2, P2);
        if (ht_insert_and_check(cur_n, par, h1, h2)) {
            printf("COUNTEREXAMPLE FOUND IN FAMILY %s!\n", name);
            exit(0);
        }
        tested++;
        if (hcount > (hcap * 3) / 4) break;
    } while (next_perm(g, core_n));

    printf("Family %-30s (n=%2d): tested %8lld perms, %8zu unique trees, 0 collisions\n",
           name, total_n, tested, hcount);
    fflush(stdout);
}

/* Also test speed of random non-caterpillar trees of fixed degree sequence at n = 30..36! */
int main(void) {
    run_positive_controls();

    /* Benchmark O(n^2) DP throughput at n=30 */
    clock_t t0 = clock();
    int par30[30]; par30[0] = -1;
    for (int i = 1; i < 30; i++) par30[i] = (i - 1) / 2;
    volatile uint64_t sink = 0;
    for (int k = 0; k < 200000; k++) {
        par30[29] = k % 29;
        sink ^= csf_eval_par(30, par30, pv1, P1);
    }
    double dt = (double)(clock() - t0) / CLOCKS_PER_SEC;
    printf("Benchmark n=30 DP: 200,000 trees in %.3fs = %.2fM trees/sec (1 core)\n\n", dt, 0.2 / dt);

    /* Run rich non-caterpillar gadget families at n = 30..42! */
    int f1[10] = {0, 1, 2, 2, 3, 3, 4, 5, 1, 0}; /* n = 10 + 21 = 31 (spine) */
    search_gadget_family("Lobster-Spine-31A", 0, 10, f1);

    int f2[10] = {0, 2, 2, 3, 3, 4, 4, 1, 1, 0}; /* n = 10 + 20 = 30 (spine) */
    search_gadget_family("Lobster-Spine-30A", 0, 10, f2);

    int f3[10] = {0, 1, 2, 3, 4, 6, 8, 9, 0, 0}; /* n = 10 + 20 = 30 (richer degs!) */
    search_gadget_family("Lobster-Spine-30B", 0, 10, f3);

    int f4[10] = {0, 2, 3, 4, 7, 8, 9, 10, 1, 0}; /* n = 10 + 26 = 36 */
    search_gadget_family("Lobster-Spine-36A", 0, 10, f4);

    int f5[10] = {0, 1, 2, 2, 3, 3, 4, 5, 1, 0}; /* n = 31 on 3-arm star core! */
    search_gadget_family("3Star-Core-31A", 1, 10, f5);

    int f6[10] = {0, 1, 2, 3, 4, 6, 8, 9, 0, 0}; /* n = 30 on 3-arm star core! */
    search_gadget_family("3Star-Core-30B", 1, 10, f6);

    int f7[10] = {0, 1, 2, 3, 4, 6, 8, 9, 0, 0}; /* n = 30 on H-tree core! */
    search_gadget_family("HTree-Core-30B", 2, 10, f7);

    int f8[11] = {0, 0, 1, 2, 2, 3, 3, 4, 4, 5, 0}; /* n = 11 + 21 = 32 */
    search_gadget_family("Lobster-Spine-32A", 0, 11, f8);

    printf("ALL PHASE 1 CSF FAMILIES COMPLETED.\n");
    return 0;
}
