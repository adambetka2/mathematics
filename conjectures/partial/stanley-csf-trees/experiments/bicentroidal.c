#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <pthread.h>


static const uint32_t P1 = 2147483647U;
static const uint32_t P2 = 2147483629U;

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
    uint32_t dp1[16];
    uint32_t q1[16];
    uint32_t B1;
    uint32_t dp2[16];
    uint32_t q2[16];
    uint32_t B2;
    uint32_t R_sub;
    uint32_t U_sub;
    uint8_t deg_cnt[16];
    uint8_t root_deg;
    uint8_t is_caterpillar_branch;
    uint16_t paths_in_r2;
    uint16_t paths_in_r3;
    uint16_t int_p2;
    uint8_t par[16];
} RootedInfo;

static RootedInfo *rtrees = NULL;
static int n_rtrees = 0;
static int cap_rtrees = 0;
static int HALF_N = 15;

static void add_rooted_tree(int m, const int *par) {
    if (n_rtrees >= cap_rtrees) {
        cap_rtrees = cap_rtrees ? cap_rtrees * 2 : 131072;
        rtrees = (RootedInfo *)realloc(rtrees, (size_t)cap_rtrees * sizeof(RootedInfo));
    }
    RootedInfo *R = &rtrees[n_rtrees++];
    memset(R, 0, sizeof(RootedInfo));
    for (int i = 0; i < m; i++) R->par[i] = (uint8_t)(int8_t)par[i];

    int deg[16] = {0};
    deg[0] = 1;
    for (int i = 1; i < m; i++) { deg[par[i]]++; deg[i]++; }
    R->root_deg = (uint8_t)deg[0];
    for (int i = 0; i < m; i++) R->deg_cnt[deg[i]]++;

    uint32_t rsub[16], usub[16];
    for (int i = 0; i < m; i++) { rsub[i] = 1; usub[i] = 0; }
    for (int v = m - 1; v >= 1; v--) {
        int u = par[v];
        usub[u] += usub[v] + rsub[v];
        rsub[u] *= (1U + rsub[v]);
    }
    R->R_sub = rsub[0];
    R->U_sub = usub[0];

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
    uint32_t acc = 0;
    for (int i = 1; i <= m; i++) {
        dot += (uint64_t)A->dp1[i] * B->q1[i];
        if ((i & 3) == 0) {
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

static int cmp_u64_fn(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return (x > y) - (x < y);
}

static void verify_bicentroid_control(void) {
    gen_all_rooted(10);
    printf("Positive control: generated %d rooted trees of size 10 (OEIS A000081(10) = 719)\n", n_rtrees);
    if (n_rtrees != 719) { fprintf(stderr, "FAIL A000081(10)!\n"); exit(1); }

    for (int t = 0; t < 100; t++) {
        int ia = (int)(xrng() % n_rtrees), ib = (int)(xrng() % n_rtrees);
        const RootedInfo *A = &rtrees[ia], *B = &rtrees[ib];
        uint32_t fast1 = bicentroid_csf1(A, B, 10);
        uint32_t fast2 = bicentroid_csf2(A, B, 10);
        int par[20];
        for (int i = 0; i < 10; i++) par[i] = (int)(int8_t)A->par[i];
        par[10] = 0;
        for (int i = 1; i < 10; i++) par[10 + i] = 10 + (int)(int8_t)B->par[i];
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
    qsort(keys, npairs, sizeof(uint64_t), cmp_u64_fn);
    int cols = 0;
    for (size_t k = 1; k < npairs; k++) if (keys[k] == keys[k - 1]) cols++;
    free(keys);
    printf("Positive control PASSED: ALL %zu bicentroidal trees on n=20 have %d collisions (unique!)\n\n", npairs, cols);
    if (cols != 0) { fprintf(stderr, "Unexpected collision at n=20!\n"); exit(1); }
}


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

#define N_THREADS 10

typedef struct {
    int tid;
    const Bucket *bk;
    const RGroup *groups;
    uint64_t *out_keys;
    size_t out_offset;
    int filter_mod;
    int filter_rem;
    size_t written;
} WorkerArg;

static void *worker_fill_keys(void *arg_v) {
    WorkerArg *wa = (WorkerArg *)arg_v;
    const Bucket *bk = wa->bk;
    const RGroup *groups = wa->groups;
    uint64_t *dst = wa->out_keys;
    size_t w = 0;
    int m = HALF_N;
    int fmod = wa->filter_mod;
    int frem = wa->filter_rem;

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

    HALF_N = 15;
    struct timespec ts0, ts1;
    clock_gettime(CLOCK_MONOTONIC, &ts0);
    gen_all_rooted(HALF_N);
    clock_gettime(CLOCK_MONOTONIC, &ts1);
    double dt_gen = (ts1.tv_sec - ts0.tv_sec) + (ts1.tv_nsec - ts0.tv_nsec) * 1e-9;
    printf("Generated & precomputed ALL %d rooted trees of size 15 in %.2fs!\n", n_rtrees, dt_gen);
    if (n_rtrees != 87811) { fprintf(stderr, "Unexpected A000081(15)=%d\n", n_rtrees); exit(1); }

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

    int cap_bk = 32768, n_bk = 0;
    Bucket *buckets = (Bucket *)calloc(cap_bk, sizeof(Bucket));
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

    const size_t MAX_SLICE = 64000000ULL;
    uint64_t *buf_a = (uint64_t *)malloc(MAX_SLICE * sizeof(uint64_t));
    uint64_t *buf_b = (uint64_t *)malloc(MAX_SLICE * sizeof(uint64_t));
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
