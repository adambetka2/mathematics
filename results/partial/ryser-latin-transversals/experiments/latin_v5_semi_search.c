#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <pthread.h>
#include <stdatomic.h>

#define MAXN 13

typedef struct { uint64_t s[4]; } Rng;
static inline uint64_t rotl64(const uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static inline uint64_t rng_next(Rng *r) {
    const uint64_t res = rotl64(r->s[1] * 5, 7) * 9;
    const uint64_t t = r->s[1] << 17;
    r->s[2] ^= r->s[0]; r->s[3] ^= r->s[1]; r->s[1] ^= r->s[2]; r->s[0] ^= r->s[3];
    r->s[2] ^= t; r->s[3] = rotl64(r->s[3], 45);
    return res;
}
static void rng_seed(Rng *r, uint64_t seed) {
    for (int i = 0; i < 4; i++) {
        seed += 0x9e3779b97f4a7c15ULL;
        uint64_t z = seed;
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
        r->s[i] = z ^ (z >> 31);
    }
}
static inline int rng_int(Rng *r, int b) { return (int)(rng_next(r) % (uint64_t)b); }
static inline double rng_dbl(Rng *r) { return (rng_next(r) >> 11) * (1.0 / 9007199254740992.0); }

static int comb_idx[1 << MAXN];
static int masks_by_pop[MAXN + 1][1800];
static int num_masks_by_pop[MAXN + 1];

static void init_comb_tables(int n) {
    memset(num_masks_by_pop, 0, sizeof(num_masks_by_pop));
    for (int m = 0; m < (1 << n); m++) {
        int p = __builtin_popcount(m);
        comb_idx[m] = num_masks_by_pop[p];
        masks_by_pop[p][num_masks_by_pop[p]++] = m;
    }
}

typedef struct { uint8_t a[MAXN][MAXN]; } Latin;

static int verify_latin(const Latin *L, int n) {
    int full = (1 << n) - 1;
    for (int r = 0; r < n; r++) {
        int m = 0;
        for (int c = 0; c < n; c++) { if (L->a[r][c] >= n) return 0; m |= (1 << L->a[r][c]); }
        if (m != full) return 0;
    }
    for (int c = 0; c < n; c++) {
        int m = 0;
        for (int r = 0; r < n; r++) m |= (1 << L->a[r][c]);
        if (m != full) return 0;
    }
    return 1;
}

static int is_semisymmetric(const Latin *L, int n) {
    for (int r = 0; r < n; r++)
        for (int c = 0; c < n; c++) {
            int s = L->a[r][c];
            if (L->a[c][s] != r) return 0;
        }
    return 1;
}

typedef struct {
    int n, k1, full_mask, stride;
    uint16_t *table;
    int *touched, num_touched;
} EvalCtx;

static void eval_ctx_init(EvalCtx *ctx, int n) {
    ctx->n = n; ctx->k1 = n / 2; ctx->full_mask = (1 << n) - 1;
    ctx->stride = num_masks_by_pop[ctx->k1];
    size_t sz = (size_t)ctx->stride * (size_t)ctx->stride;
    ctx->table = (uint16_t *)calloc(sz, sizeof(uint16_t));
    ctx->touched = (int *)malloc(sz * sizeof(int));
    ctx->num_touched = 0;
}
static void eval_ctx_free(EvalCtx *ctx) { free(ctx->table); free(ctx->touched); }

static void mitm_top(EvalCtx *ctx, const Latin *L, int r, int cm, int sm) {
    if (r == ctx->k1) {
        int idx = comb_idx[cm] * ctx->stride + comb_idx[sm];
        if (ctx->table[idx] == 0) ctx->touched[ctx->num_touched++] = idx;
        ctx->table[idx]++;
        return;
    }
    const uint8_t *row = L->a[r];
    int avail = ctx->full_mask ^ cm;
    while (avail) {
        int c = __builtin_ctz(avail); avail &= avail - 1;
        int s = row[c];
        if (sm & (1 << s)) continue;
        mitm_top(ctx, L, r + 1, cm | (1 << c), sm | (1 << s));
    }
}
static uint64_t mitm_bot(EvalCtx *ctx, const Latin *L, int r, int cm, int sm) {
    int n = ctx->n;
    if (r == n - 1) {
        uint64_t sum = 0;
        const uint8_t *row = L->a[n - 1];
        int rem_c = ctx->full_mask ^ cm, rem_s = ctx->full_mask ^ sm, avail = rem_c;
        while (avail) {
            int c = __builtin_ctz(avail); avail &= avail - 1;
            int s = row[c];
            if (!(rem_s & (1 << s))) continue;
            sum += ctx->table[comb_idx[rem_c ^ (1 << c)] * ctx->stride + comb_idx[rem_s ^ (1 << s)]];
        }
        return sum;
    }
    uint64_t sum = 0;
    const uint8_t *row = L->a[r];
    int avail = ctx->full_mask ^ cm;
    while (avail) {
        int c = __builtin_ctz(avail); avail &= avail - 1;
        int s = row[c];
        if (sm & (1 << s)) continue;
        sum += mitm_bot(ctx, L, r + 1, cm | (1 << c), sm | (1 << s));
    }
    return sum;
}
static uint64_t count_full(EvalCtx *ctx, const Latin *L) {
    ctx->num_touched = 0;
    mitm_top(ctx, L, 0, 0, 0);
    uint64_t ans = mitm_bot(ctx, L, ctx->k1, 0, 0);
    for (int i = 0; i < ctx->num_touched; i++) ctx->table[ctx->touched[i]] = 0;
    ctx->num_touched = 0;
    return ans;
}

// ---------- DIRECT SEMISYMMETRIC LATIN SQUARE GENERATOR & LARGE-NEIGHBORHOOD MUTATOR ----------
// A semisymmetric Latin square is a partition of ALL n^2 ordered pairs (r, c) into:
//   - 1-cycles (x, x, x)  [uses pair (x, x)]
//   - 3-cycles {(a,b,c), (b,c,a), (c,a,b)}  [uses 3 distinct pairs (a,b), (b,c), (c,a) when not a=b=c!]
//   Wait: if a=b != c, {(a,a,c), (a,c,a), (c,a,a)} ALSO uses 3 distinct pairs (a,a), (a,c), (c,a)!!
//   In EVERY case, picking (a,b) -> c forces (b,c) -> a and (c,a) -> b, AND also prevents
//   duplicate symbols in rows/cols? Check!
//   If every ordered pair (r, c) is assigned a unique s = L[r][c] AND (r, c, s) -> (c, s, r) -> (s, r, c)
//   is a bijection on all n^2 triples:
//     - Fixed r, does s take all n values as c varies?
//       If L[r][c1] = s = L[r][c2], then by cyclic invariance L[s][r] = c1 AND L[s][r] = c2 -> c1 = c2!!
//     - Fixed c, does s take all n values as r varies?
//       If L[r1][c] = s = L[r2][c], then by cyclic invariance L[c][s] = r1 AND L[c][s] = r2 -> r1 = r2!!
//   OMG!! A SEMISYMMETRIC LATIN SQUARE IS **EXACTLY** A DECOMPOSITION OF THE COMPLETE DIRECTED GRAPH
//   (WITH LOOPS) K_n^+ INTO DIRECTED 3-CYCLES (a->b->c->a) AND LOOPS (a->a)!!
//   (Note: a=b!=c corresponds to loop (a->a) + 2-cycle (a->c->a), i.e., edges (a,a), (a,c), (c,a)!)
//   Check edge count: n^2 edges = k loops + (n^2 - k)/3 triangles!
//   So ANY partial semisymmetric square (with k_rem unassigned directed edges) is completed by
//   exact MRV backtracking choosing a directed triangle (a->b->c->a) covering the most-constrained edge (a,b)!

static int bt_nodes_left;

static int complete_semisym_bt(int8_t L[MAXN][MAXN], int n, int rem_edges, Rng *rng) {
    if (rem_edges == 0) return 1;
    if (--bt_nodes_left <= 0) return 0;

    // MRV: pick unassigned edge (a, b) with FEWEST valid completions c!
    int best_a = -1, best_b = -1, best_cnt = n + 1;
    int best_cands[MAXN];

    for (int a = 0; a < n; a++) {
        for (int b = 0; b < n; b++) {
            if (L[a][b] != -1) continue;
            int cands[MAXN], cnt = 0;
            if (a == b) {
                // Can be 1-cycle (a,a,a) OR 3-orbit {(a,a,c), (a,c,a), (c,a,a)} with c != a!
                cands[cnt++] = a;
                for (int c = 0; c < n; c++) {
                    if (c == a) continue;
                    if (L[a][c] == -1 && L[c][a] == -1) cands[cnt++] = c;
                }
            } else {
                // Must be 3-orbit {(a,b,c), (b,c,a), (c,a,b)}!
                // Wait: could c == a? Then edges are (a,b), (b,a), (a,a)!
                // Could c == b? Then edges are (a,b), (b,b), (b,a)!
                // Could c != a, b? Then edges are (a,b), (b,c), (c,a)!
                for (int c = 0; c < n; c++) {
                    if (L[b][c] == -1 && L[c][a] == -1) cands[cnt++] = c;
                }
            }
            if (cnt == 0) return 0;
            if (cnt < best_cnt || (cnt == best_cnt && rng_int(rng, 4) == 0)) {
                best_cnt = cnt; best_a = a; best_b = b;
                memcpy(best_cands, cands, (size_t)cnt * sizeof(int));
                if (cnt == 1) goto found_mrv;
            }
        }
    }
found_mrv:
    // Shuffle best_cands randomly!
    for (int i = best_cnt - 1; i > 0; i--) {
        int j = rng_int(rng, i + 1);
        int t = best_cands[i]; best_cands[i] = best_cands[j]; best_cands[j] = t;
    }

    int a = best_a, b = best_b;
    for (int i = 0; i < best_cnt; i++) {
        int c = best_cands[i];
        if (a == b && b == c) {
            L[a][a] = (int8_t)a;
            if (complete_semisym_bt(L, n, rem_edges - 1, rng)) return 1;
            L[a][a] = -1;
        } else {
            // Double-check the 3 pairs (a,b), (b,c), (c,a) are distinct!
            // If a==b!=c: (a,a), (a,c), (c,a) -> distinct!
            // If a!=b, c==a: (a,b), (b,a), (a,a) -> distinct!
            // If a!=b, c==b: (a,b), (b,b), (b,a) -> distinct!
            // If a,b,c all distinct: (a,b), (b,c), (c,a) -> distinct!
            L[a][b] = (int8_t)c; L[b][c] = (int8_t)a; L[c][a] = (int8_t)b;
            if (complete_semisym_bt(L, n, rem_edges - 3, rng)) return 1;
            L[a][b] = -1; L[b][c] = -1; L[c][a] = -1;
        }
    }
    return 0;
}

static int gen_random_semisym(Latin *out, int n, Rng *rng) {
    int8_t L[MAXN][MAXN];
    for (int tries = 0; tries < 50; tries++) {
        memset(L, -1, sizeof(L));
        bt_nodes_left = 3000;
        if (complete_semisym_bt(L, n, n * n, rng)) {
            for (int r = 0; r < n; r++)
                for (int c = 0; c < n; c++) out->a[r][c] = (uint8_t)L[r][c];
            return 1;
        }
    }
    return 0;
}

// Destroy k_del random orbits of a semisymmetric Latin square and re-complete via MRV backtracking!
static int mutate_semisym(Latin *L_io, int n, int k_del, Rng *rng) {
    int8_t L[MAXN][MAXN];
    for (int r = 0; r < n; r++) for (int c = 0; c < n; c++) L[r][c] = (int8_t)L_io->a[r][c];
    int rem = 0;
    for (int d = 0; d < k_del; d++) {
        int a = rng_int(rng, n), b = rng_int(rng, n);
        if (L[a][b] == -1) continue;
        int c = L[a][b];
        if (a == b && b == c) {
            L[a][a] = -1; rem += 1;
        } else {
            L[a][b] = -1; L[b][c] = -1; L[c][a] = -1; rem += 3;
        }
    }
    if (rem == 0) return 0;
    bt_nodes_left = 1500;
    if (complete_semisym_bt(L, n, rem, rng)) {
        for (int r = 0; r < n; r++) for (int c = 0; c < n; c++) L_io->a[r][c] = (uint8_t)L[r][c];
        return 1;
    }
    return 0;
}

// ---------- GLOBAL SHARED STATE ----------
static int G_N = 9;
static double G_SECS = 20.0;
static pthread_mutex_t G_LOCK = PTHREAD_MUTEX_INITIALIZER;
static uint64_t G_BEST = UINT64_MAX;
static Latin G_BEST_L;
static atomic_uint_fast64_t G_EVALS = 0;
static atomic_int G_STOP = 0;

static double now_sec(void) {
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}

typedef struct { int tid; double t0; } WArg;

static void *worker_semi(void *argp) {
    WArg *wa = (WArg *)argp;
    int tid = wa->tid, n = G_N;
    double t_end = wa->t0 + G_SECS;
    Rng rng; rng_seed(&rng, (uint64_t)time(NULL) ^ ((uint64_t)(tid + 555) * 0x9e3779b97f4a7c15ULL));
    EvalCtx ctx; eval_ctx_init(&ctx, n);

    int restart = 0;
    while (!atomic_load(&G_STOP) && now_sec() < t_end) {
        Latin cur;
        if (restart % 3 == 0 || G_BEST == UINT64_MAX) {
            if (!gen_random_semisym(&cur, n, &rng)) continue;
        } else {
            pthread_mutex_lock(&G_LOCK);
            cur = G_BEST_L;
            pthread_mutex_unlock(&G_LOCK);
            mutate_semisym(&cur, n, 4 + rng_int(&rng, 5), &rng);
        }
        restart++;

        uint64_t cv = count_full(&ctx, &cur); atomic_fetch_add(&G_EVALS, 1);
        if (cv < G_BEST) {
            pthread_mutex_lock(&G_LOCK);
            if (cv < G_BEST) {
                G_BEST = cv; G_BEST_L = cur;
                printf("[t=%.2fs T%d] NEW BEST SEMISYM: %llu (valid=%d, semi=%d)\n",
                       now_sec() - wa->t0, tid, (unsigned long long)cv,
                       verify_latin(&cur, n), is_semisymmetric(&cur, n));
                fflush(stdout);
                if (cv == 0) atomic_store(&G_STOP, 1);
            }
            pthread_mutex_unlock(&G_LOCK);
        }

        int steps = (n == 9) ? 4000 : 2500;
        double T_hi = (tid % 3 == 0) ? 0.35 : (tid % 3 == 1 ? 0.15 : 0.06);
        double T_lo = 0.001;
        for (int s = 0; s < steps && !atomic_load(&G_STOP); s++) {
            if ((s & 63) == 0 && now_sec() >= t_end) break;
            double frac = (double)s / steps;
            double T = T_hi * pow(T_lo / T_hi, frac);

            Latin cand = cur;
            int k_del = (frac > 0.6) ? (3 + rng_int(&rng, 3)) : (3 + rng_int(&rng, 6));
            if (!mutate_semisym(&cand, n, k_del, &rng)) continue;

            uint64_t v = count_full(&ctx, &cand); atomic_fetch_add(&G_EVALS, 1);
            double d = log((double)v + 1.0) - log((double)cv + 1.0);
            if (v <= cv || rng_dbl(&rng) < exp(-d / T)) {
                cur = cand; cv = v;
                if (v < G_BEST) {
                    pthread_mutex_lock(&G_LOCK);
                    if (v < G_BEST) {
                        G_BEST = v; G_BEST_L = cand;
                        printf("[t=%.2fs T%d] NEW BEST SEMISYM: %llu (valid=%d, semi=%d)\n",
                               now_sec() - wa->t0, tid, (unsigned long long)v,
                               verify_latin(&cand, n), is_semisymmetric(&cand, n));
                        fflush(stdout);
                        if (v == 0) atomic_store(&G_STOP, 1);
                    }
                    pthread_mutex_unlock(&G_LOCK);
                }
            }
        }
    }
    eval_ctx_free(&ctx);
    return NULL;
}

int main(int argc, char **argv) {
    if (argc < 3) { printf("Usage: %s <n> <seconds>\n", argv[0]); return 1; }
    G_N = atoi(argv[1]); G_SECS = atof(argv[2]);
    init_comb_tables(G_N);
    printf("=== DIRECT SEMISYMMETRIC LATIN SEARCH: n=%d, time=%.1fs ===\n", G_N, G_SECS);
    fflush(stdout);
    double t0 = now_sec();
    pthread_t th[10]; WArg args[10];
    for (int i = 0; i < 10; i++) { args[i].tid = i; args[i].t0 = t0; pthread_create(&th[i], NULL, worker_semi, &args[i]); }
    for (int i = 0; i < 10; i++) pthread_join(th[i], NULL);
    double dt = now_sec() - t0;
    printf("=== DONE SEMISYM n=%d in %.2fs | evals=%llu (%.1f/s) | BEST=%llu (valid=%d, semi=%d) ===\n",
           G_N, dt, (unsigned long long)atomic_load(&G_EVALS), atomic_load(&G_EVALS)/dt,
           (unsigned long long)G_BEST, verify_latin(&G_BEST_L, G_N), is_semisymmetric(&G_BEST_L, G_N));
    for (int r = 0; r < G_N; r++) {
        for (int c = 0; c < G_N; c++) printf("%2d ", G_BEST_L.a[r][c]);
        printf("\n");
    }
    return 0;
}
