#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <pthread.h>
#include <stdatomic.h>

#define MAXN 13

// ---------- FAST PRNG (xoshiro256**) ----------
typedef struct {
    uint64_t s[4];
} Rng;

static inline uint64_t rotl64(const uint64_t x, int k) {
    return (x << k) | (x >> (64 - k));
}

static inline uint64_t rng_next(Rng *r) {
    const uint64_t res = rotl64(r->s[1] * 5, 7) * 9;
    const uint64_t t = r->s[1] << 17;
    r->s[2] ^= r->s[0];
    r->s[3] ^= r->s[1];
    r->s[1] ^= r->s[2];
    r->s[0] ^= r->s[3];
    r->s[2] ^= t;
    r->s[3] = rotl64(r->s[3], 45);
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

static inline int rng_int(Rng *r, int bound) {
    return (int)(rng_next(r) % (uint64_t)bound);
}

static inline double rng_double(Rng *r) {
    return (rng_next(r) >> 11) * (1.0 / 9007199254740992.0);
}

// ---------- GLOBAL COMBINATORIAL TABLES (READ-ONLY AFTER INIT) ----------
static int comb_idx[1 << MAXN];
static int masks_by_pop[MAXN + 1][1800];
static int num_masks_by_pop[MAXN + 1];

static void init_comb_tables(int n) {
    memset(num_masks_by_pop, 0, sizeof(num_masks_by_pop));
    int lim = 1 << n;
    for (int m = 0; m < lim; m++) {
        int p = __builtin_popcount(m);
        comb_idx[m] = num_masks_by_pop[p];
        masks_by_pop[p][num_masks_by_pop[p]++] = m;
    }
}

// ---------- LATIN SQUARE REPRESENTATION & VERIFIER ----------
typedef struct {
    uint8_t a[MAXN][MAXN]; // L[r][c] = s
} Latin;

static int verify_latin(const Latin *L, int n) {
    int full = (1 << n) - 1;
    for (int r = 0; r < n; r++) {
        int m = 0;
        for (int c = 0; c < n; c++) {
            int s = L->a[r][c];
            if (s >= n) return 0;
            m |= (1 << s);
        }
        if (m != full) return 0;
    }
    for (int c = 0; c < n; c++) {
        int m = 0;
        for (int r = 0; r < n; r++) {
            m |= (1 << L->a[r][c]);
        }
        if (m != full) return 0;
    }
    return 1;
}

static void print_latin(const Latin *L, int n) {
    for (int r = 0; r < n; r++) {
        for (int c = 0; c < n; c++) {
            printf("%2d ", L->a[r][c]);
        }
        printf("\n");
    }
}

// ---------- FAST PER-THREAD EXACT COUNTER CONTEXT ----------
typedef struct {
    int n;
    int k1;
    int full_mask;
    int stride;
    uint16_t *table;
    int *touched;
    int num_touched;

    int k_top;
    int k_bot;
    uint32_t *pt_a;
    uint32_t *pt_b;
    uint32_t *pt_c;
} EvalCtx;

static void eval_ctx_init(EvalCtx *ctx, int n) {
    ctx->n = n;
    ctx->k1 = n / 2;
    ctx->full_mask = (1 << n) - 1;
    ctx->stride = num_masks_by_pop[ctx->k1];
    size_t sz = (size_t)ctx->stride * (size_t)ctx->stride;
    ctx->table = (uint16_t *)calloc(sz, sizeof(uint16_t));
    ctx->touched = (int *)malloc(sz * sizeof(int));
    ctx->num_touched = 0;

    ctx->k_top = n / 2;
    ctx->k_bot = n - ctx->k_top;
    int max_dim = 0;
    for (int p = 0; p <= n; p++)
        if (num_masks_by_pop[p] > max_dim) max_dim = num_masks_by_pop[p];
    size_t psz = (size_t)max_dim * (size_t)max_dim;
    ctx->pt_a = (uint32_t *)calloc(psz, sizeof(uint32_t));
    ctx->pt_b = (uint32_t *)calloc(psz, sizeof(uint32_t));
    ctx->pt_c = (uint32_t *)calloc(psz, sizeof(uint32_t));
}

static void eval_ctx_free(EvalCtx *ctx) {
    free(ctx->table);
    free(ctx->touched);
    free(ctx->pt_a);
    free(ctx->pt_b);
    free(ctx->pt_c);
}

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
        int c = __builtin_ctz(avail);
        avail &= avail - 1;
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
        int rem_c = ctx->full_mask ^ cm;
        int rem_s = ctx->full_mask ^ sm;
        int avail = rem_c;
        while (avail) {
            int c = __builtin_ctz(avail);
            avail &= avail - 1;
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
        int c = __builtin_ctz(avail);
        avail &= avail - 1;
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

static void pt_enum_full(const Latin *L, int n, int r, int r_end,
                         int cm, int sm, int stride, uint32_t *arr) {
    if (r == r_end) {
        arr[comb_idx[cm] * stride + comb_idx[sm]]++;
        return;
    }
    const uint8_t *row = L->a[r];
    int avail = ((1 << n) - 1) ^ cm;
    while (avail) {
        int c = __builtin_ctz(avail);
        avail &= avail - 1;
        int s = row[c];
        if (sm & (1 << s)) continue;
        pt_enum_full(L, n, r + 1, r_end, cm | (1 << c), sm | (1 << s), stride, arr);
    }
}

static uint64_t pt_query_skip1(const Latin *L, int n, int r, int r_end,
                               int skipped, int cm, int sm, int stride_p1, const uint32_t *sum_cs) {
    if (r == r_end) {
        if (!skipped) return 0;
        int full = (1 << n) - 1;
        return sum_cs[comb_idx[full ^ cm] * stride_p1 + comb_idx[full ^ sm]];
    }
    uint64_t tot = 0;
    if (!skipped) tot += pt_query_skip1(L, n, r + 1, r_end, 1, cm, sm, stride_p1, sum_cs);
    const uint8_t *row = L->a[r];
    int avail = ((1 << n) - 1) ^ cm;
    while (avail) {
        int c = __builtin_ctz(avail);
        avail &= avail - 1;
        int s = row[c];
        if (sm & (1 << s)) continue;
        tot += pt_query_skip1(L, n, r + 1, r_end, skipped, cm | (1 << c), sm | (1 << s), stride_p1, sum_cs);
    }
    return tot;
}

static void propagate_p_to_p1_u32(int n, int p, const uint32_t *src, uint32_t *tmp, uint32_t *dst) {
    int np = num_masks_by_pop[p];
    int np1 = num_masks_by_pop[p + 1];
    int full = (1 << n) - 1;

    memset(tmp, 0, (size_t)np1 * (size_t)np * sizeof(uint32_t));
    for (int i = 0; i < np; i++) {
        const uint32_t *srow = src + (size_t)i * np;
        // Quick skip if row is all zero
        int any = 0;
        for (int j = 0; j < np; j++) { if (srow[j]) { any = 1; break; } }
        if (!any) continue;
        int cm = masks_by_pop[p][i];
        int addable = full ^ cm;
        while (addable) {
            int bit = addable & -addable;
            addable ^= bit;
            uint32_t *trow = tmp + (size_t)comb_idx[cm | bit] * np;
            for (int j = 0; j < np; j++) trow[j] += srow[j];
        }
    }

    memset(dst, 0, (size_t)np1 * (size_t)np1 * sizeof(uint32_t));
    for (int j = 0; j < np; j++) {
        int sm = masks_by_pop[p][j];
        int addable = full ^ sm;
        int targets[MAXN];
        int nt = 0;
        while (addable) {
            int bit = addable & -addable;
            addable ^= bit;
            targets[nt++] = comb_idx[sm | bit];
        }
        for (int i = 0; i < np1; i++) {
            uint32_t v = tmp[(size_t)i * np + j];
            if (!v) continue;
            uint32_t *drow = dst + (size_t)i * np1;
            for (int t = 0; t < nt; t++) drow[targets[t]] += v;
        }
    }
}

static uint64_t count_partial(EvalCtx *ctx, const Latin *L) {
    int n = ctx->n;
    int kt = ctx->k_top;
    int kb = ctx->k_bot;
    uint64_t total = 0;

    int nt = num_masks_by_pop[kt];
    int nt1 = num_masks_by_pop[kt + 1];
    memset(ctx->pt_a, 0, (size_t)nt * (size_t)nt * sizeof(uint32_t));
    pt_enum_full(L, n, 0, kt, 0, 0, nt, ctx->pt_a);
    propagate_p_to_p1_u32(n, kt, ctx->pt_a, ctx->pt_b, ctx->pt_c);
    total += pt_query_skip1(L, n, kt, n, 0, 0, 0, nt1, ctx->pt_c);

    int nb = num_masks_by_pop[kb];
    int nb1 = num_masks_by_pop[kb + 1];
    memset(ctx->pt_a, 0, (size_t)nb * (size_t)nb * sizeof(uint32_t));
    pt_enum_full(L, n, kt, n, 0, 0, nb, ctx->pt_a);
    propagate_p_to_p1_u32(n, kb, ctx->pt_a, ctx->pt_b, ctx->pt_c);
    total += pt_query_skip1(L, n, 0, kt, 0, 0, 0, nb1, ctx->pt_c);

    return total;
}

// ---------- LATIN SQUARE MOVES ----------

// 1. Row-pair Kempe cycle swap (returns 1 if nontrivial swap done)
static int move_row_cycle(Latin *L, int n, Rng *rng) {
    int r1 = rng_int(rng, n);
    int r2 = rng_int(rng, n - 1);
    if (r2 >= r1) r2++;

    uint8_t pos2[MAXN];
    for (int c = 0; c < n; c++) pos2[L->a[r2][c]] = (uint8_t)c;

    int visited[MAXN] = {0};
    int cyc_cols[MAXN][MAXN];
    int cyc_len[MAXN];
    int ncyc = 0;

    for (int c = 0; c < n; c++) {
        if (visited[c]) continue;
        int cur = c, len = 0;
        while (!visited[cur]) {
            visited[cur] = 1;
            cyc_cols[ncyc][len++] = cur;
            cur = pos2[L->a[r1][cur]];
        }
        cyc_len[ncyc++] = len;
    }
    if (ncyc <= 1) return 0;

    // Pick a cycle (50% prefer shortest, 50% uniform)
    int pick;
    if (rng_int(rng, 2) == 0) {
        int minlen = n + 1;
        for (int i = 0; i < ncyc; i++) if (cyc_len[i] < minlen) minlen = cyc_len[i];
        int cands[MAXN], nc = 0;
        for (int i = 0; i < ncyc; i++) if (cyc_len[i] == minlen) cands[nc++] = i;
        pick = cands[rng_int(rng, nc)];
    } else {
        pick = rng_int(rng, ncyc);
    }

    for (int i = 0; i < cyc_len[pick]; i++) {
        int c = cyc_cols[pick][i];
        uint8_t tmp = L->a[r1][c];
        L->a[r1][c] = L->a[r2][c];
        L->a[r2][c] = tmp;
    }
    return 1;
}

// 2. Col-pair Kempe cycle swap
static int move_col_cycle(Latin *L, int n, Rng *rng) {
    int c1 = rng_int(rng, n);
    int c2 = rng_int(rng, n - 1);
    if (c2 >= c1) c2++;

    uint8_t pos2[MAXN];
    for (int r = 0; r < n; r++) pos2[L->a[r][c2]] = (uint8_t)r;

    int visited[MAXN] = {0};
    int cyc_rows[MAXN][MAXN];
    int cyc_len[MAXN];
    int ncyc = 0;

    for (int r = 0; r < n; r++) {
        if (visited[r]) continue;
        int cur = r, len = 0;
        while (!visited[cur]) {
            visited[cur] = 1;
            cyc_rows[ncyc][len++] = cur;
            cur = pos2[L->a[cur][c1]];
        }
        cyc_len[ncyc++] = len;
    }
    if (ncyc <= 1) return 0;

    int pick = rng_int(rng, ncyc);
    for (int i = 0; i < cyc_len[pick]; i++) {
        int r = cyc_rows[pick][i];
        uint8_t tmp = L->a[r][c1];
        L->a[r][c1] = L->a[r][c2];
        L->a[r][c2] = tmp;
    }
    return 1;
}

// 3. Symbol-pair Kempe cycle swap (triality!)
static int move_sym_cycle(Latin *L, int n, Rng *rng) {
    int s1 = rng_int(rng, n);
    int s2 = rng_int(rng, n - 1);
    if (s2 >= s1) s2++;

    uint8_t c_of_s1[MAXN], c_of_s2[MAXN], r_of_s2_in_c[MAXN];
    for (int r = 0; r < n; r++) {
        for (int c = 0; c < n; c++) {
            if (L->a[r][c] == s1) c_of_s1[r] = (uint8_t)c;
            else if (L->a[r][c] == s2) {
                c_of_s2[r] = (uint8_t)c;
                r_of_s2_in_c[c] = (uint8_t)r;
            }
        }
    }

    int visited[MAXN] = {0};
    int cyc_rows[MAXN][MAXN];
    int cyc_len[MAXN];
    int ncyc = 0;

    for (int r = 0; r < n; r++) {
        if (visited[r]) continue;
        int cur = r, len = 0;
        while (!visited[cur]) {
            visited[cur] = 1;
            cyc_rows[ncyc][len++] = cur;
            cur = r_of_s2_in_c[c_of_s1[cur]];
        }
        cyc_len[ncyc++] = len;
    }
    if (ncyc <= 1) return 0;

    int pick = rng_int(rng, ncyc);
    for (int i = 0; i < cyc_len[pick]; i++) {
        int r = cyc_rows[pick][i];
        L->a[r][c_of_s1[r]] = (uint8_t)s2;
        L->a[r][c_of_s2[r]] = (uint8_t)s1;
    }
    return 1;
}

// 4. Jacobson-Matthews proper-to-proper Markov step (provably ergodic!)
// Uses 3D incidence representation on the fly (n <= 13 -> 2197 bytes, tiny!).
static void move_jm(Latin *L, int n, Rng *rng) {
    int8_t M[MAXN][MAXN][MAXN];
    memset(M, 0, sizeof(M));
    for (int r = 0; r < n; r++)
        for (int c = 0; c < n; c++)
            M[r][c][L->a[r][c]] = 1;

    int improper = 0;
    int ir = 0, ic = 0, is = 0; // coordinates of the -1 cell when improper

    int steps = 0;
    do {
        int r0, c0, s0;
        if (!improper) {
            // Pick a random 0 cell (r0, c0, s0)
            r0 = rng_int(rng, n);
            c0 = rng_int(rng, n);
            s0 = rng_int(rng, n - 1);
            if (s0 >= L->a[r0][c0]) s0++;
            // Wait: M may have been updated; pick genuinely zero cell
            while (M[r0][c0][s0] != 0) {
                r0 = rng_int(rng, n);
                c0 = rng_int(rng, n);
                s0 = rng_int(rng, n);
            }
        } else {
            r0 = ir; c0 = ic; s0 = is;
        }

        // Find r1 with M[r1][c0][s0] == 1 (1 choice if proper, 2 if improper)
        int r_cands[2], nr = 0;
        for (int r = 0; r < n; r++) if (M[r][c0][s0] == 1) r_cands[nr++] = r;
        int r1 = r_cands[nr == 1 ? 0 : rng_int(rng, 2)];

        int c_cands[2], nc = 0;
        for (int c = 0; c < n; c++) if (M[r0][c][s0] == 1) c_cands[nc++] = c;
        int c1 = c_cands[nc == 1 ? 0 : rng_int(rng, 2)];

        int s_cands[2], ns = 0;
        for (int s = 0; s < n; s++) if (M[r0][c0][s] == 1) s_cands[ns++] = s;
        int s1 = s_cands[ns == 1 ? 0 : rng_int(rng, 2)];

        // Apply +-1 subcube
        M[r0][c0][s0]++;
        M[r1][c1][s0]++;
        M[r1][c0][s1]++;
        M[r0][c1][s1]++;

        M[r1][c0][s0]--;
        M[r0][c1][s0]--;
        M[r0][c0][s1]--;
        M[r1][c1][s1]--;

        if (M[r1][c1][s1] == -1) {
            improper = 1;
            ir = r1; ic = c1; is = s1;
        } else {
            improper = 0;
        }
        steps++;
    } while (improper && steps < 5000);

    if (!improper) {
        for (int r = 0; r < n; r++)
            for (int c = 0; c < n; c++)
                for (int s = 0; s < n; s++)
                    if (M[r][c][s] == 1) { L->a[r][c] = (uint8_t)s; break; }
    }
}

static void random_move(Latin *L, int n, Rng *rng) {
    int kind = rng_int(rng, 100);
    if (kind < 25) {
        if (!move_row_cycle(L, n, rng)) move_jm(L, n, rng);
    } else if (kind < 50) {
        if (!move_col_cycle(L, n, rng)) move_jm(L, n, rng);
    } else if (kind < 75) {
        if (!move_sym_cycle(L, n, rng)) move_jm(L, n, rng);
    } else {
        move_jm(L, n, rng);
    }
}

// ---------- STRUCTURED INITIAL SEEDS ----------
static void seed_cyclic(Latin *L, int n) {
    for (int r = 0; r < n; r++)
        for (int c = 0; c < n; c++)
            L->a[r][c] = (uint8_t)((r + c) % n);
}

// Dihedral group D_m of order 2m (elements 0..m-1 rotations, m..2m-1 reflections)
// For odd m (e.g. m=5, n=10), Sylow 2-subgroup is Z_2 -> 0 full transversals!
static void seed_dihedral(Latin *L, int n) {
    int m = n / 2;
    for (int r = 0; r < n; r++) {
        for (int c = 0; c < n; c++) {
            int r_ref = r >= m, c_ref = c >= m;
            int ra = r % m, ca = c % m;
            int s;
            if (!r_ref && !c_ref) s = (ra + ca) % m;
            else if (!r_ref && c_ref) s = m + ((ca - ra + m) % m);
            else if (r_ref && !c_ref) s = m + ((ra + ca) % m);
            else s = (ca - ra + m) % m;
            L->a[r][c] = (uint8_t)s;
        }
    }
}

// Dicyclic group Dic_3 of order 12 (Sylow 2-subgroup is Z_4, cyclic -> 0 full transversals!)
// Elements: a^i (i=0..5) and a^i b (i=0..5), with a^6=1, b^2=a^3, b a = a^{-1} b.
static void seed_dic3(Latin *L) {
    for (int r = 0; r < 12; r++) {
        for (int c = 0; c < 12; c++) {
            int rb = r >= 6, cb = c >= 6;
            int ri = r % 6, ci = c % 6;
            int s;
            if (!rb && !cb) s = (ri + ci) % 6;
            else if (!rb && cb) s = 6 + ((ri + ci) % 6);
            else if (rb && !cb) s = 6 + ((ri - ci + 6) % 6);
            else s = (ri - ci + 3 + 6) % 6;
            L->a[r][c] = (uint8_t)s;
        }
    }
}

// Turn-square from Z_{2m}: take 2x2 intercalates and flip random subset
static void seed_turn_cyclic(Latin *L, int n, Rng *rng) {
    seed_cyclic(L, n);
    int flips = 1 + rng_int(rng, n * 2);
    for (int i = 0; i < flips; i++) move_row_cycle(L, n, rng);
}

// For odd n = 2m+1, construct a parity-biased / Z_{n-1}-heavy Latin square by fast SA
// maximizing agreement with Z_{n-1} on [0..n-2]x[0..n-2] OR minimizing Z_2 bad cells!
static void seed_parity_biased(Latin *L, int n, Rng *rng, int style) {
    seed_cyclic(L, n);
    for (int i = 0; i < 40; i++) move_jm(L, n, rng);

    // style 0: maximize overlap with Z_{n-1} on top-left (n-1)x(n-1)
    // style 1: minimize Z_2 bad cells with split |A| = (n/2) (or n/2+1, whichever is ODD!)
    int k_odd = (n / 2) | 1; // odd subset size near n/2 (for n=9: 5; n=11: 5; n=13: 7)
    int best_score = 1000000;
    auto_score:;
    int cur_score = 0;
    for (int r = 0; r < n; r++) {
        for (int c = 0; c < n; c++) {
            int s = L->a[r][c];
            if (style == 0) {
                if (r < n - 1 && c < n - 1 && s != (r + c) % (n - 1)) cur_score++;
            } else {
                int pr = (r < k_odd), pc = (c < k_odd), ps = (s < k_odd);
                if ((pr ^ pc ^ ps) == 1) cur_score++;
            }
        }
    }
    best_score = cur_score;
    for (int iter = 0; iter < 4000; iter++) {
        Latin cand = *L;
        random_move(&cand, n, rng);
        int sc = 0;
        for (int r = 0; r < n; r++) {
            for (int c = 0; c < n; c++) {
                int s = cand.a[r][c];
                if (style == 0) {
                    if (r < n - 1 && c < n - 1 && s != (r + c) % (n - 1)) sc++;
                } else {
                    int pr = (r < k_odd), pc = (c < k_odd), ps = (s < k_odd);
                    if ((pr ^ pc ^ ps) == 1) sc++;
                }
            }
        }
        double T = 2.0 * pow(0.05, (double)iter / 4000.0);
        if (sc <= cur_score || rng_double(rng) < exp((cur_score - sc) / T)) {
            *L = cand;
            cur_score = sc;
            if (sc < best_score) best_score = sc;
        }
    }
    (void)best_score;
}

// Construct Latin square with an embedded Z_m subsquare in the bottom-right m x m block
// (works for any m <= n/2: e.g. m=4 in n=9,10,11; m=6 in n=12,13!)
static void seed_with_Zm_subsquare(Latin *L, int n, int m, Rng *rng) {
    // Fast SA maximizing exact match to Z_m on [n-m..n-1]x[n-m..n-1] with symbols [n-m..n-1]
    seed_cyclic(L, n);
    for (int i = 0; i < 30; i++) move_jm(L, n, rng);
    int b = n - m;
    int cur = 0;
    for (int r = b; r < n; r++)
        for (int c = b; c < n; c++)
            if (L->a[r][c] != (uint8_t)(b + ((r - b + c - b) % m))) cur++;
    for (int iter = 0; iter < 15000 && cur > 0; iter++) {
        Latin cand = *L;
        random_move(&cand, n, rng);
        int sc = 0;
        for (int r = b; r < n; r++)
            for (int c = b; c < n; c++)
                if (cand.a[r][c] != (uint8_t)(b + ((r - b + c - b) % m))) sc++;
        double T = 1.5 * pow(0.02, (double)iter / 15000.0);
        if (sc <= cur || rng_double(rng) < exp((cur - sc) / T)) {
            *L = cand;
            cur = sc;
        }
    }
}

// ---------- MULTI-THREADED SEARCH ENGINE ----------
static int G_N = 11;
static int G_MODE = 0; // 0 = full transversals (Ryser), 1 = (n-1)-partial transversals (RBS)
static double G_SECONDS = 30.0;
static int G_THREADS = 10;

static pthread_mutex_t G_LOCK = PTHREAD_MUTEX_INITIALIZER;
static uint64_t G_BEST_VAL = UINT64_MAX;
static Latin G_BEST_LATIN;
static atomic_uint_fast64_t G_TOTAL_EVALS = 0;
static atomic_int G_STOP = 0;

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}

typedef struct {
    int tid;
    double t_start;
} WorkerArg;

static uint64_t eval_latin(EvalCtx *ctx, const Latin *L) {
    if (G_MODE == 0) return count_full(ctx, L);
    else return count_partial(ctx, L);
}

static void init_seed_for_thread(Latin *L, int n, int tid, int restart, Rng *rng) {
    int kind = (tid + restart * 3) % 7;
    if (G_MODE == 0) {
        // Odd orders (9, 11, 13)
        if (kind == 0 || kind == 1) seed_parity_biased(L, n, rng, 1); // Z_2 parity obstructed!
        else if (kind == 2 || kind == 3) seed_parity_biased(L, n, rng, 0); // Z_{n-1} heavy!
        else if (kind == 4) {
            int m = (n >= 12) ? 6 : 4;
            seed_with_Zm_subsquare(L, n, m, rng);
        } else if (kind == 5) {
            seed_cyclic(L, n);
            for (int i = 0; i < 15; i++) move_jm(L, n, rng);
        } else {
            // Restart from perturbed global best if available!
            pthread_mutex_lock(&G_LOCK);
            int has_best = (G_BEST_VAL < UINT64_MAX);
            if (has_best) *L = G_BEST_LATIN;
            pthread_mutex_unlock(&G_LOCK);
            if (!has_best) seed_parity_biased(L, n, rng, 1);
            else {
                int kicks = 2 + rng_int(rng, 6);
                for (int i = 0; i < kicks; i++) random_move(L, n, rng);
            }
        }
    } else {
        // Even orders (6, 8, 10, 12) for (n-1)-partial transversals
        if (kind == 0) seed_cyclic(L, n);
        else if (kind == 1) {
            if (n == 12) seed_dic3(L);
            else seed_dihedral(L, n);
        } else if (kind == 2) {
            seed_turn_cyclic(L, n, rng);
        } else if (kind == 3) {
            int m = (n >= 12) ? 6 : (n >= 8 ? 4 : 2);
            seed_with_Zm_subsquare(L, n, m, rng);
        } else if (kind == 4) {
            seed_cyclic(L, n);
            for (int i = 0; i < 30; i++) move_jm(L, n, rng);
        } else {
            pthread_mutex_lock(&G_LOCK);
            int has_best = (G_BEST_VAL < UINT64_MAX);
            if (has_best) *L = G_BEST_LATIN;
            pthread_mutex_unlock(&G_LOCK);
            if (!has_best) seed_cyclic(L, n);
            else {
                int kicks = 2 + rng_int(rng, 5);
                for (int i = 0; i < kicks; i++) random_move(L, n, rng);
            }
        }
    }
}

static void *worker_fn(void *argp) {
    WorkerArg *wa = (WorkerArg *)argp;
    int tid = wa->tid;
    int n = G_N;

    Rng rng;
    rng_seed(&rng, (uint64_t)time(NULL) ^ ((uint64_t)(tid + 1) * 0x9e3779b97f4a7c15ULL));

    EvalCtx ctx;
    eval_ctx_init(&ctx, n);

    int restart = 0;
    while (!atomic_load(&G_STOP) && (now_sec() - wa->t_start) < G_SECONDS) {
        Latin cur;
        init_seed_for_thread(&cur, n, tid, restart++, &rng);
        uint64_t cur_val = eval_latin(&ctx, &cur);
        atomic_fetch_add(&G_TOTAL_EVALS, 1);

        Latin loc_best = cur;
        uint64_t loc_best_val = cur_val;

        if (cur_val < G_BEST_VAL) {
            pthread_mutex_lock(&G_LOCK);
            if (cur_val < G_BEST_VAL) {
                G_BEST_VAL = cur_val;
                G_BEST_LATIN = cur;
                printf("[t=%.1fs T%d] NEW GLOBAL BEST: %llu (verified=%d)\n",
                       now_sec() - wa->t_start, tid, (unsigned long long)cur_val, verify_latin(&cur, n));
                fflush(stdout);
                if (cur_val == 0) atomic_store(&G_STOP, 1);
            }
            pthread_mutex_unlock(&G_LOCK);
        }

        // Log-scale simulated annealing + steep local polish!
        // Because transversal counts span orders of magnitude, log(val + 1) temperature works smoothly!
        double T_hi = (tid % 2 == 0) ? 0.35 : 0.15;
        double T_lo = 0.002;
        int steps_per_run = (n <= 10) ? 15000 : (n == 11 ? 8000 : 1200);
        int stale = 0;

        for (int step = 0; step < steps_per_run && !atomic_load(&G_STOP); step++) {
            if ((step & 63) == 0 && (now_sec() - wa->t_start) >= G_SECONDS) break;

            double frac = (double)step / (double)steps_per_run;
            double T = T_hi * pow(T_lo / T_hi, frac);

            Latin cand = cur;
            // In last 20% of run, do pure single-move fine polishing
            if (frac < 0.8 && rng_int(&rng, 10) == 0) {
                random_move(&cand, n, &rng);
                random_move(&cand, n, &rng);
            } else {
                random_move(&cand, n, &rng);
            }

            uint64_t cval = eval_latin(&ctx, &cand);
            atomic_fetch_add(&G_TOTAL_EVALS, 1);

            double delta = log((double)cval + 1.0) - log((double)cur_val + 1.0);
            if (cval <= cur_val || rng_double(&rng) < exp(-delta / T)) {
                cur = cand;
                cur_val = cval;
                if (cval < loc_best_val) {
                    loc_best_val = cval;
                    loc_best = cand;
                    stale = 0;
                    if (cval < G_BEST_VAL) {
                        pthread_mutex_lock(&G_LOCK);
                        if (cval < G_BEST_VAL) {
                            G_BEST_VAL = cval;
                            G_BEST_LATIN = cand;
                            printf("[t=%.1fs T%d] NEW GLOBAL BEST: %llu (verified=%d)\n",
                                   now_sec() - wa->t_start, tid, (unsigned long long)cval, verify_latin(&cand, n));
                            fflush(stdout);
                            if (cval == 0) atomic_store(&G_STOP, 1);
                        }
                        pthread_mutex_unlock(&G_LOCK);
                    }
                } else {
                    stale++;
                }
            } else {
                stale++;
            }

            // Re-center on local best if stuck late in run
            if (stale > steps_per_run / 5) {
                cur = loc_best;
                cur_val = loc_best_val;
                stale = 0;
            }
        }
    }

    eval_ctx_free(&ctx);
    return NULL;
}

int main(int argc, char **argv) {
    if (argc < 4) {
        printf("Usage: %s <n> <mode: 0=full, 1=partial> <seconds> [threads]\n", argv[0]);
        return 1;
    }
    G_N = atoi(argv[1]);
    G_MODE = atoi(argv[2]);
    G_SECONDS = atof(argv[3]);
    if (argc >= 5) G_THREADS = atoi(argv[4]);

    init_comb_tables(G_N);
    printf("=== LATIN SEARCH: n=%d, mode=%s, time=%.1fs, threads=%d ===\n",
           G_N, G_MODE == 0 ? "FULL_TRANSVERSALS" : "(n-1)_PARTIAL_TRANSVERSALS",
           G_SECONDS, G_THREADS);
    fflush(stdout);

    double t0 = now_sec();
    pthread_t th[32];
    WorkerArg args[32];
    for (int i = 0; i < G_THREADS; i++) {
        args[i].tid = i;
        args[i].t_start = t0;
        pthread_create(&th[i], NULL, worker_fn, &args[i]);
    }
    for (int i = 0; i < G_THREADS; i++) pthread_join(th[i], NULL);

    double dt = now_sec() - t0;
    uint64_t evals = atomic_load(&G_TOTAL_EVALS);
    printf("=== DONE in %.2fs | evals=%llu (%.1f/sec) | BEST=%llu (valid=%d) ===\n",
           dt, (unsigned long long)evals, evals / dt,
           (unsigned long long)G_BEST_VAL, verify_latin(&G_BEST_LATIN, G_N));

    // Double-check best with fresh context
    EvalCtx chk;
    eval_ctx_init(&chk, G_N);
    uint64_t f_chk = count_full(&chk, &G_BEST_LATIN);
    uint64_t p_chk = (G_N <= 12) ? count_partial(&chk, &G_BEST_LATIN) : 0;
    printf("RE-VERIFIED BEST: full=%llu, (n-1)-partial=%llu\n",
           (unsigned long long)f_chk, (unsigned long long)p_chk);
    print_latin(&G_BEST_LATIN, G_N);
    eval_ctx_free(&chk);
    return 0;
}
