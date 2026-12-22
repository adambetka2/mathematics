#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <pthread.h>


static const uint32_t P1 = 2147483647U;
static const uint32_t P2 = 2147483629U;

static inline uint32_t mul1(uint32_t a, uint32_t b) {
    uint64_t p = (uint64_t)a * b;
    uint64_t r = (p >> 31) + (p & 2147483647ULL);
    r = (r >> 31) + (r & 2147483647ULL);
    return (uint32_t)(r >= P1 ? r - P1 : r);
}
static inline uint32_t add1(uint32_t a, uint32_t b) { uint32_t s = a + b; return s >= P1 ? s - P1 : s; }
static inline uint32_t sub1(uint32_t a, uint32_t b) { return a >= b ? a - b : a + P1 - b; }
static inline uint32_t mul2(uint32_t a, uint32_t b) { return (uint32_t)(((uint64_t)a * b) % P2); }
static inline uint32_t add2(uint32_t a, uint32_t b) { uint32_t s = a + b; return s >= P2 ? s - P2 : s; }
static inline uint32_t sub2(uint32_t a, uint32_t b) { return a >= b ? a - b : a + P2 - b; }

static uint64_t rng_st = 0x9e3779b97f4a7c15ULL;
static inline uint64_t xrng(void) {
    uint64_t x = rng_st; x ^= x << 13; x ^= x >> 7; x ^= x << 17; return rng_st = x;
}

static uint32_t pv1[80], pv2[80];
static uint32_t qv1, rv1;

static void csf_par_full(int n, const int *par, uint32_t *out1, uint32_t *out2) {
    uint32_t dp1[80][81], dp2[80][81];
    int sz[80];
    for (int i = 0; i < n; i++) { sz[i] = 1; dp1[i][1] = 1; dp2[i][1] = 1; }
    for (int v = n - 1; v >= 1; v--) {
        int u = par[v], su = sz[u], sv = sz[v];
        uint32_t bv1 = 0, bv2 = 0;
        for (int k = 1; k <= sv; k++) {
            bv1 = add1(bv1, mul1(dp1[v][k], pv1[k]));
            bv2 = add2(bv2, mul2(dp2[v][k], pv2[k]));
        }
        uint32_t n1[81] = {0}, n2[81] = {0};
        for (int ku = 1; ku <= su; ku++) {
            uint32_t au1 = dp1[u][ku], au2 = dp2[u][ku];
            n1[ku] = add1(n1[ku], mul1(au1, bv1));
            n2[ku] = add2(n2[ku], mul2(au2, bv2));
            for (int kv = 1; kv <= sv; kv++) {
                n1[ku + kv] = sub1(n1[ku + kv], mul1(au1, dp1[v][kv]));
                n2[ku + kv] = sub2(n2[ku + kv], mul2(au2, dp2[v][kv]));
            }
        }
        sz[u] = su + sv;
        for (int k = 1; k <= sz[u]; k++) { dp1[u][k] = n1[k]; dp2[u][k] = n2[k]; }
    }
    uint32_t a1 = 0, a2 = 0;
    for (int k = 1; k <= n; k++) {
        a1 = add1(a1, mul1(dp1[0][k], pv1[k]));
        a2 = add2(a2, mul2(dp2[0][k], pv2[k]));
    }
    *out1 = a1; *out2 = a2;
}

static uint32_t subtree_poly_eval(int n, const int *par) {
    uint32_t R[80];
    for (int i = 0; i < n; i++) R[i] = qv1;
    uint32_t total = 0;
    for (int v = n - 1; v >= 1; v--) {
        int u = par[v];
        total = add1(total, mul1(R[v], rv1));
        R[u] = mul1(R[u], add1(rv1, R[v]));
    }
    total = add1(total, R[0]);
    return total;
}

static inline uint64_t sm64(uint64_t x) {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}
static int cmp_u64(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return (x > y) - (x < y);
}
static uint64_t rhash(int n, int adj[][80], int deg[], int u, int p) {
    uint64_t ch[80]; int nc = 0;
    for (int i = 0; i < deg[u]; i++) if (adj[u][i] != p) ch[nc++] = rhash(n, adj, deg, adj[u][i], u);
    qsort(ch, nc, sizeof(uint64_t), cmp_u64);
    uint64_t h = 0x123456789abcdef0ULL ^ (uint64_t)(nc * 1000003ULL);
    for (int i = 0; i < nc; i++) h = sm64(h ^ sm64(ch[i] + (uint64_t)(i + 1) * 0x9e3779b97f4a7c15ULL));
    return h;
}
static uint64_t iso_hash(int n, const int *par) {
    int adj[80][80], deg[80] = {0};
    for (int i = 1; i < n; i++) { adj[par[i]][deg[par[i]]++] = i; adj[i][deg[i]++] = par[i]; }
    int rem = n, cd[80], al[80];
    for (int i = 0; i < n; i++) { cd[i] = deg[i]; al[i] = 1; }
    while (rem > 2) {
        int lv[80], nl = 0;
        for (int i = 0; i < n; i++) if (al[i] && cd[i] <= 1) lv[nl++] = i;
        for (int k = 0; k < nl; k++) {
            int u = lv[k]; al[u] = 0; rem--;
            for (int j = 0; j < deg[u]; j++) cd[adj[u][j]]--;
        }
    }
    int c[2], nc = 0;
    for (int i = 0; i < n; i++) if (al[i]) c[nc++] = i;
    uint64_t h0 = rhash(n, adj, deg, c[0], -1);
    if (nc == 1) return h0;
    uint64_t h1 = rhash(n, adj, deg, c[1], -1);
    if (h0 > h1) { uint64_t t = h0; h0 = h1; h1 = t; }
    return sm64(h0 ^ sm64(h1 + 0xdeadbeefULL));
}


static int btvw_product(const int *a, int p, const int *b, int q, int *out) {
    int len = 0;
    for (int j = 0; j < q; j++) {
        for (int rep = 0; rep < b[j]; rep++) {
            for (int i = 0; i < p; i++) {
                if (rep > 0 && i == 0) {
                    out[len - 1] += a[0];
                } else {
                    out[len++] = a[i];
                }
            }
        }
    }
    return len;
}

static int build_comp_tree(const int *c, int k, int gadget_type, int *par) {
    par[0] = -1;
    for (int i = 1; i < k; i++) par[i] = i - 1;
    int cur = k;
    for (int i = 0; i < k; i++) {
        int mult = c[i] - 1;
        for (int m = 0; m < mult; m++) {
            int a, b, d, e;
            if (gadget_type == 0) {
                a = cur++; par[a] = i;
            } else if (gadget_type == 1) {
                a = cur++; par[a] = i; b = cur++; par[b] = a;
            } else if (gadget_type == 2) {
                a = cur++; par[a] = i; b = cur++; par[b] = a; d = cur++; par[d] = a;
            } else if (gadget_type == 3) {
                a = cur++; par[a] = i; b = cur++; par[b] = a; d = cur++; par[d] = b;
            } else {
                a = cur++; par[a] = i; b = cur++; par[b] = a; d = cur++; par[d] = b; e = cur++; par[e] = b;
            }
        }
    }
    return cur;
}

static void run_eisenstat_gordon_noncaterpillar_test(void) {
    printf("=== PART 1: EISENSTAT-GORDON / ALISTE-PRIETO SUBTREE-COLLIDING NON-CATERPILLARS (n=30..64) ===\n");
    int a0[2] = {1, 2}, a0r[2] = {2, 1}, b0[2] = {1, 3};
    int c1[64], c2[64], par1[80], par2[80];
    int k1 = btvw_product(a0, 2, b0, 2, c1);
    int k2 = btvw_product(a0r, 2, b0, 2, c2);
    int b0r[2] = {3, 1};
    int c3[64]; int k3 = btvw_product(a0, 2, b0r, 2, c3);
    int n1 = build_comp_tree(c1, k1, 0, par1);
    int n2 = build_comp_tree(c2, k2, 0, par2);
    int par3[80], n3 = build_comp_tree(c3, k3, 0, par3);
    uint32_t s1 = subtree_poly_eval(n1, par1);
    uint32_t s2 = subtree_poly_eval(n2, par2);
    uint32_t s3 = subtree_poly_eval(n3, par3);
    printf("Control caterpillars: n1=%d S1=%u | n2=%d S2=%u (eq S1? %d, iso eq? %d) | n3=%d S3=%u (eq S1? %d, iso eq? %d)\n",
           n1, s1, n2, s2, s1 == s2, iso_hash(n1, par1) == iso_hash(n2, par2),
           n3, s3, s1 == s3, iso_hash(n1, par1) == iso_hash(n3, par3));

    int n1g = build_comp_tree(c1, k1, 2, par1);
    int n2g = build_comp_tree(c2, k2, 2, par2);
    int n3g = build_comp_tree(c3, k3, 2, par3);
    uint32_t s1g = subtree_poly_eval(n1g, par1);
    uint32_t s2g = subtree_poly_eval(n2g, par2);
    uint32_t s3g = subtree_poly_eval(n3g, par3);
    printf("Control NON-CATERPILLAR (cherry gadget): n=%d S1=%u S2=%u (eq? %d, non-iso? %d) S3=%u (eq? %d, non-iso? %d)\n",
           n1g, s1g, s2g, s1g == s2g, iso_hash(n1g, par1) != iso_hash(n2g, par2),
           s3g, s1g == s3g, iso_hash(n1g, par1) != iso_hash(n3g, par3));

    long long pairs_tested = 0, subtree_collisions = 0, csf_collisions = 0;

    for (int trial = 0; trial < 250000; trial++) {
        int p = 2 + (int)(xrng() % 3);
        int q = 2 + (int)(xrng() % 3);
        int a[4], ar[4], b[4], br[4];
        int sa = 0, sb = 0;
        for (int i = 0; i < p; i++) { a[i] = 1 + (int)(xrng() % 3); ar[p - 1 - i] = a[i]; sa += a[i]; }
        for (int i = 0; i < q; i++) { b[i] = 1 + (int)(xrng() % 3); br[q - 1 - i] = b[i]; sb += b[i]; }
        if (sa * sb > 24) continue;
        int gtype = 1 + (int)(xrng() % 4);
        int cA[64], cB[64];
        int kA = btvw_product(a, p, b, q, cA);
        int kB = (trial & 1) ? btvw_product(ar, p, b, q, cB) : btvw_product(a, p, br, q, cB);
        if (kA != kB) continue;
        int tot = kA;
        for (int i = 0; i < kA; i++) tot += (cA[i] - 1) * (gtype == 1 ? 2 : (gtype <= 3 ? 3 : 4));
        if (tot < 30 || tot > 64) continue;

        int p1[80], p2[80];
        int nA = build_comp_tree(cA, kA, gtype, p1);
        int nB = build_comp_tree(cB, kB, gtype, p2);
        if (nA != nB) continue;
        if (iso_hash(nA, p1) == iso_hash(nB, p2)) continue;

        pairs_tested++;
        uint32_t sp1 = subtree_poly_eval(nA, p1);
        uint32_t sp2 = subtree_poly_eval(nB, p2);
        if (sp1 == sp2) subtree_collisions++;

        uint32_t x1a, x2a, x1b, x2b;
        csf_par_full(nA, p1, &x1a, &x2a);
        csf_par_full(nB, p2, &x1b, &x2b);
        if (x1a == x1b && x2a == x2b) {
            csf_collisions++;
            printf("\n!!! CSF COUNTEREXAMPLE FOUND IN EISENSTAT-GORDON NON-CATERPILLAR AT n=%d !!!\n", nA);
            printf("gtype=%d, k=%d, cA=", gtype, kA);
            for (int i = 0; i < kA; i++) printf("%d,", cA[i]);
            printf(" cB=");
            for (int i = 0; i < kB; i++) printf("%d,", cB[i]);
            printf("\n");
            exit(0);
        }
    }
    printf("Eisenstat-Gordon Non-Caterpillar sweep (n=30..64): %lld non-iso pairs tested, %lld IDENTICAL subtree polynomials, %lld CSF collisions!\n\n",
           pairs_tested, subtree_collisions, csf_collisions);
    fflush(stdout);
}


typedef struct {
    uint32_t dp1[16];
    uint32_t dp2[16];
    uint32_t B1, B2;
    uint32_t R_sub, U_sub;
    uint8_t deg_cnt[16];
    uint8_t par[16];
} RTree;

static RTree *by_sz[16];
static int cnt_sz[16];

static void gen_rooted_by_size(int m) {
    int cap = 40000;
    by_sz[m] = (RTree *)malloc(cap * sizeof(RTree));
    cnt_sz[m] = 0;
    int L[32], par[32];
    for (int i = 1; i <= m; i++) L[i] = i - 1;
    while (1) {
        int last[32]; par[0] = -1; last[0] = 0;
        for (int i = 1; i < m; i++) { par[i] = last[L[i + 1] - 1]; last[L[i + 1]] = i; }
        RTree *R = &by_sz[m][cnt_sz[m]++];
        memset(R, 0, sizeof(RTree));
        for (int i = 0; i < m; i++) R->par[i] = (uint8_t)(int8_t)par[i];
        int deg[16] = {0}; deg[0] = 1;
        for (int i = 1; i < m; i++) { deg[par[i]]++; deg[i]++; }
        for (int i = 0; i < m; i++) R->deg_cnt[deg[i]]++;
        uint32_t rs[16], us[16];
        for (int i = 0; i < m; i++) { rs[i] = 1; us[i] = 0; }
        for (int v = m - 1; v >= 1; v--) {
            int u = par[v]; us[u] += us[v] + rs[v]; rs[u] *= (1U + rs[v]);
        }
        R->R_sub = rs[0]; R->U_sub = us[0];
        uint32_t dp1[16][17], dp2[16][17]; int sz[16];
        for (int i = 0; i < m; i++) { sz[i] = 1; dp1[i][1] = 1; dp2[i][1] = 1; }
        for (int v = m - 1; v >= 1; v--) {
            int u = par[v], su = sz[u], sv = sz[v];
            uint32_t bv1 = 0, bv2 = 0;
            for (int k = 1; k <= sv; k++) {
                bv1 = add1(bv1, mul1(dp1[v][k], pv1[k]));
                bv2 = add2(bv2, mul2(dp2[v][k], pv2[k]));
            }
            uint32_t n1[17] = {0}, n2[17] = {0};
            for (int ku = 1; ku <= su; ku++) {
                n1[ku] = add1(n1[ku], mul1(dp1[u][ku], bv1));
                n2[ku] = add2(n2[ku], mul2(dp2[u][ku], bv2));
                for (int kv = 1; kv <= sv; kv++) {
                    n1[ku + kv] = sub1(n1[ku + kv], mul1(dp1[u][ku], dp1[v][kv]));
                    n2[ku + kv] = sub2(n2[ku + kv], mul2(dp2[u][ku], dp2[v][kv]));
                }
            }
            sz[u] = su + sv;
            for (int k = 1; k <= sz[u]; k++) { dp1[u][k] = n1[k]; dp2[u][k] = n2[k]; }
        }
        uint32_t b1 = 0, b2 = 0;
        for (int k = 1; k <= m; k++) {
            R->dp1[k] = dp1[0][k]; R->dp2[k] = dp2[0][k];
            b1 = add1(b1, mul1(dp1[0][k], pv1[k]));
            b2 = add2(b2, mul2(dp2[0][k], pv2[k]));
        }
        R->B1 = b1; R->B2 = b2;
        int p = m; while (p >= 2 && L[p] <= 1) p--; if (p < 2) break;
        int q = p - 1; while (L[q] != L[p] - 1) q--;
        int per = p - q;
        for (int i = p; i <= m; i++) L[i] = L[i - per];
    }
}

static void radix_sort_u64(uint64_t *a, uint64_t *tmp, size_t n) {
    if (n <= 1) return;
    size_t cnt[65536];
    uint64_t *src = a, *dst = tmp;
    for (int sh = 0; sh < 64; sh += 16) {
        memset(cnt, 0, sizeof(cnt));
        for (size_t i = 0; i < n; i++) cnt[(src[i] >> sh) & 0xFFFF]++;
        size_t s = 0;
        for (int b = 0; b < 65536; b++) { size_t c = cnt[b]; cnt[b] = s; s += c; }
        for (size_t i = 0; i < n; i++) dst[cnt[(src[i] >> sh) & 0xFFFF]++] = src[i];
        uint64_t *sw = src; src = dst; dst = sw;
    }
}

#define N_THR 10
typedef struct {
    int tid;
    int s1, s2, s3;
    int fmod, frem;
    uint64_t *buf;
    size_t written;
} Uni3Arg;

static void *worker_uni3(void *av) {
    Uni3Arg *wa = (Uni3Arg *)av;
    int s1 = wa->s1, s2 = wa->s2, s3 = wa->s3;
    int n1 = cnt_sz[s1], n2 = cnt_sz[s2], n3 = cnt_sz[s3];
    const RTree *T1s = by_sz[s1], *T2s = by_sz[s2], *T3s = by_sz[s3];
    uint64_t *dst = wa->buf;
    size_t w = 0;
    int fmod = wa->fmod, frem = wa->frem;

    long long pair_id = 0;
    for (int j = 0; j < n2; j++) {
        const RTree *B = &T2s[j];
        int k_start = (s2 == s3) ? j : 0;
        for (int k = k_start; k < n3; k++) {
            if ((pair_id++ % N_THR) != wa->tid) continue;
            const RTree *C = &T3s[k];

            int sm = 1 + s2 + s3;
            uint32_t m1[32] = {0}, m2[32] = {0};
            uint32_t t1[20] = {0}, t2[20] = {0};
            t1[1] = B->B1; t2[1] = B->B2;
            for (int x = 1; x <= s2; x++) {
                t1[1 + x] = sub1(0, B->dp1[x]);
                t2[1 + x] = sub2(0, B->dp2[x]);
            }
            for (int ku = 1; ku <= 1 + s2; ku++) {
                uint32_t u1 = t1[ku], u2 = t2[ku];
                m1[ku] = add1(m1[ku], mul1(u1, C->B1));
                m2[ku] = add2(m2[ku], mul2(u2, C->B2));
                for (int kv = 1; kv <= s3; kv++) {
                    m1[ku + kv] = sub1(m1[ku + kv], mul1(u1, C->dp1[kv]));
                    m2[ku + kv] = sub2(m2[ku + kv], mul2(u2, C->dp2[kv]));
                }
            }
            uint32_t BM1 = 0, BM2 = 0;
            for (int x = 1; x <= sm; x++) {
                BM1 = add1(BM1, mul1(m1[x], pv1[x]));
                BM2 = add2(BM2, mul2(m2[x], pv2[x]));
            }
            uint32_t Q1[16], Q2[16];
            for (int a = 1; a <= s1; a++) {
                uint32_t q1 = 0, q2 = 0;
                for (int x = 1; x <= sm; x++) {
                    q1 = add1(q1, mul1(m1[x], pv1[x + a]));
                    q2 = add2(q2, mul2(m2[x], pv2[x + a]));
                }
                Q1[a] = q1; Q2[a] = q2;
            }
            uint64_t sub_base = (uint64_t)B->U_sub + B->R_sub + C->U_sub + C->R_sub;
            uint64_t rprod_bc = (uint64_t)(1U + B->R_sub) * (1U + C->R_sub);

            int i_end = (s1 == s2) ? (j + 1) : n1;
            for (int i = 0; i < i_end; i++) {
                const RTree *A = &T1s[i];
                if (fmod > 1) {
                    uint64_t ssub = sub_base + A->U_sub + A->R_sub + rprod_bc * (1ULL + A->R_sub);
                    if ((int)(ssub & (fmod - 1)) != frem) continue;
                }
                uint32_t acc1 = 0, acc2 = 0;
                for (int a = 1; a <= s1; a++) {
                    acc1 = add1(acc1, mul1(A->dp1[a], Q1[a]));
                    acc2 = add2(acc2, mul2(A->dp2[a], Q2[a]));
                }
                uint32_t h1 = sub1(mul1(BM1, A->B1), acc1);
                uint32_t h2 = sub2(mul2(BM2, A->B2), acc2);
                dst[w++] = ((uint64_t)h1 << 32) | (uint64_t)h2;
            }
        }
    }
    wa->written = w;
    return NULL;
}

int main(void) {
    for (int i = 1; i < 80; i++) {
        pv1[i] = (uint32_t)(xrng() % (P1 - 2)) + 1;
        pv2[i] = (uint32_t)(xrng() % (P2 - 2)) + 1;
    }
    qv1 = (uint32_t)(xrng() % (P1 - 2)) + 1;
    rv1 = (uint32_t)(xrng() % (P1 - 2)) + 1;

    run_eisenstat_gordon_noncaterpillar_test();

    printf("=== PART 2: 10-CORE EXHAUSTIVE 3-BRANCH UNICENTROIDAL n = 30 SCAN ===\n");
    for (int m = 1; m <= 14; m++) gen_rooted_by_size(m);
    printf("Precomputed ALL rooted trees up to size 14 (cnt[14] = %d).\n", cnt_sz[14]);

    {
        const RTree *A = &by_sz[6][5], *B = &by_sz[5][3], *C = &by_sz[3][1];
        int par[15]; par[0] = -1;
        par[1] = 0; for (int i = 1; i < 6; i++) par[1 + i] = 1 + (int)(int8_t)A->par[i];
        par[7] = 0; for (int i = 1; i < 5; i++) par[7 + i] = 7 + (int)(int8_t)B->par[i];
        par[12] = 0; for (int i = 1; i < 3; i++) par[12 + i] = 12 + (int)(int8_t)C->par[i];
        uint32_t f1, f2; csf_par_full(15, par, &f1, &f2);
        uint32_t t1[20]={0}, m1[32]={0}; t1[1]=B->B1;
        for (int x=1;x<=5;x++) t1[1+x]=sub1(0, B->dp1[x]);
        for (int ku=1;ku<=6;ku++) { m1[ku]=add1(m1[ku], mul1(t1[ku], C->B1));
            for (int kv=1;kv<=3;kv++) m1[ku+kv]=sub1(m1[ku+kv], mul1(t1[ku], C->dp1[kv])); }
        uint32_t BM1=0; for (int x=1;x<=9;x++) BM1=add1(BM1, mul1(m1[x], pv1[x]));
        uint32_t acc1=0;
        for (int a=1;a<=6;a++) { uint32_t q=0; for (int x=1;x<=9;x++) q=add1(q, mul1(m1[x], pv1[x+a])); acc1=add1(acc1, mul1(A->dp1[a], q)); }
        uint32_t w1 = sub1(mul1(BM1, A->B1), acc1);
        if (w1 != f1) { fprintf(stderr, "FAIL 3-branch formula! w1=%u f1=%u\n", w1, f1); exit(1); }
        printf("Positive control PASSED: 3-branch fast dot-product formula matches full DP (%u == %u)!\n", w1, f1);
    }

    const size_t MAX_SL = 60000000ULL;
    uint64_t *buf_a = (uint64_t *)malloc(MAX_SL * sizeof(uint64_t));
    uint64_t *buf_b = (uint64_t *)malloc(MAX_SL * sizeof(uint64_t));
    uint64_t *tbuf[N_THR];
    for (int t = 0; t < N_THR; t++) tbuf[t] = (uint64_t *)malloc((MAX_SL / N_THR + 2000000ULL) * sizeof(uint64_t));

    int triples[][3] = {
        {10, 10, 9}, {11, 9, 9}, {11, 10, 8}, {12, 9, 8}, {12, 10, 7},
        {11, 11, 7}, {13, 8, 8}, {13, 9, 7}, {12, 11, 6}, {13, 10, 6},
        {14, 8, 7}, {14, 9, 6}, {12, 12, 5}, {13, 11, 5}, {14, 10, 5}
    };
    int n_tri = 15;
    long long grand = 0, cols = 0;
    struct timespec ts0, ts1;
    clock_gettime(CLOCK_MONOTONIC, &ts0);

    for (int ti = 0; ti < n_tri; ti++) {
        int s1 = triples[ti][0], s2 = triples[ti][1], s3 = triples[ti][2];
        long long est;
        if (s1 == s2 && s2 == s3) est = (long long)cnt_sz[s1] * (cnt_sz[s1]+1) / 2 * (cnt_sz[s1]+2) / 3;
        else if (s1 == s2) est = ((long long)cnt_sz[s1] * (cnt_sz[s1] + 1) / 2) * cnt_sz[s3];
        else if (s2 == s3) est = (long long)cnt_sz[s1] * ((long long)cnt_sz[s2] * (cnt_sz[s2] + 1) / 2);
        else est = (long long)cnt_sz[s1] * cnt_sz[s2] * cnt_sz[s3];

        int fmod = 1;
        while ((est / fmod) > 36000000LL) fmod <<= 1;
        long long tri_cnt = 0;
        for (int frem = 0; frem < fmod; frem++) {
            pthread_t th[N_THR];
            Uni3Arg ar[N_THR];
            for (int t = 0; t < N_THR; t++) {
                ar[t].tid = t; ar[t].s1 = s1; ar[t].s2 = s2; ar[t].s3 = s3;
                ar[t].fmod = fmod; ar[t].frem = frem; ar[t].buf = tbuf[t]; ar[t].written = 0;
                pthread_create(&th[t], NULL, worker_uni3, &ar[t]);
            }
            size_t tot = 0;
            for (int t = 0; t < N_THR; t++) {
                pthread_join(th[t], NULL);
                memcpy(buf_a + tot, tbuf[t], ar[t].written * sizeof(uint64_t));
                tot += ar[t].written;
            }
            tri_cnt += (long long)tot;
            radix_sort_u64(buf_a, buf_b, tot);
            for (size_t k = 1; k < tot; k++) {
                if (buf_a[k] == buf_a[k - 1]) {
                    cols++;
                    printf("\n!!! 3-BRANCH UNICENTROIDAL n=30 CSF COLLISION FOUND IN (%d,%d,%d) key=0x%016llx !!!\n",
                           s1, s2, s3, (unsigned long long)buf_a[k]);
                    fflush(stdout);
                }
            }
        }
        grand += tri_cnt;
        clock_gettime(CLOCK_MONOTONIC, &ts1);
        double el = (ts1.tv_sec - ts0.tv_sec) + (ts1.tv_nsec - ts0.tv_nsec) * 1e-9;
        printf("  Triple (%2d,%2d,%2d): %11lld trees | cum=%11lld | %.1fs (%.1fM/s) | cols=%lld\n",
               s1, s2, s3, tri_cnt, grand, el, (grand / 1e6) / (el > 0.01 ? el : 0.01), cols);
        fflush(stdout);
    }
    printf("\n=== 3-BRANCH UNICENTROIDAL n = 30 SCAN COMPLETE: %lld trees, %lld collisions ===\n", grand, cols);
    return 0;
}
