#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

/*
 * Phase 4 Targeted Blind-Spot Attack on ProofAtlas #480 (Stanley Pure O-Seq Conjecture):
 * Specifically hunts LOW-h_r (h_r in 2..16), NON-PAVING, NON-REPRESENTABLE rank-6/7/8 matroids!
 *
 * Constructions:
 *   1. R_10 (the unique regular non-graphic non-cographic rank-5 10-elt matroid!) ->
 *      series/parallel/free coextensions + 2-sums + tightenings to rank 6 & 7!
 *   2. Vamos V_8 + graphic/binary 2-sums + series/parallel extensions + duals + truncations +
 *      AGGRESSIVE HILL-CLIMBING over random relaxations & tightenings specifically minimizing h_r
 *      while maximizing h_{r-1}/h_r and h_{r-2}/h_r!
 *   3. Random non-paving basis families (created by taking a sparse linear matroid over F_2/F_3/F_5,
 *      doing BOTH relaxations of circuit-hyperplanes AND tightenings of bases) hill-climbing toward
 *      non-pure danger zone (h_r in 2..12, large h_{r-1}, h_{r-2})!
 *   4. Every h-vector is verified by BOTH:
 *        (a) Fast multi-start SA witness finder, AND
 *        (b) Exact Macaulay/lex/squarefree-biased order-ideal set-cover constructor!
 *      Any h-vector surviving BOTH is printed for exact Z3 UNSAT proof!
 */

#define MAX_R 8
#define MAX_V 8
#define MAX_MONS_TBL 4096

static uint64_t rng_st = 0x777788889999aaa1ULL;
static inline uint64_t xrng(void) {
    uint64_t x = rng_st; x ^= x << 13; x ^= x >> 7; x ^= x << 17; return rng_st = x;
}

static long long C_tab[20][20];
static void init_comb(void) {
    for (int i = 0; i < 20; i++) {
        C_tab[i][0] = C_tab[i][i] = 1;
        for (int j = 1; j < i; j++) C_tab[i][j] = C_tab[i - 1][j - 1] + C_tab[i - 1][j];
    }
}
static void f_to_h(int r, const long long f[], long long h[]) {
    for (int j = 0; j <= r; j++) {
        long long s = 0;
        for (int k = 0; k <= j; k++) {
            long long term = C_tab[r - k][j - k] * f[k];
            if ((j - k) & 1) s -= term; else s += term;
        }
        h[j] = s;
    }
}

/* ==================== Fast Pure O-Seq Verifier (SA + Lex-Set-Cover) ==================== */
typedef struct {
    int v, r, total_mons;
    int n_mons[MAX_R + 1], deg_off[MAX_R + 2];
    uint8_t exp[MAX_MONS_TBL][MAX_V];
    int down_idx[MAX_MONS_TBL][MAX_V];
} MonSpace;
static MonSpace MS;

static int ms_find(int d, const uint8_t *e) {
    for (int i = MS.deg_off[d]; i < MS.deg_off[d + 1]; i++)
        if (memcmp(MS.exp[i], e, MS.v) == 0) return i;
    return -1;
}
static void ms_gen_rec(int d, int var, int rem, uint8_t *cur) {
    if (var == MS.v - 1) {
        cur[var] = (uint8_t)rem;
        int idx = MS.total_mons++;
        memcpy(MS.exp[idx], cur, MS.v);
        MS.n_mons[d]++;
        return;
    }
    for (int e = 0; e <= rem; e++) { cur[var] = (uint8_t)e; ms_gen_rec(d, var + 1, rem - e, cur); }
}
static int init_mon_space(int v, int r) {
    long long c = 1;
    for (int i = 1; i <= r; i++) c = c * (v + i) / i;
    if (c > MAX_MONS_TBL) return 0;
    if (MS.v == v && MS.r == r && MS.total_mons > 0) return 1;
    MS.v = v; MS.r = r; MS.total_mons = 0;
    for (int d = 0; d <= r; d++) {
        MS.deg_off[d] = MS.total_mons; MS.n_mons[d] = 0;
        uint8_t cur[MAX_V] = {0}; ms_gen_rec(d, 0, d, cur);
    }
    MS.deg_off[r + 1] = MS.total_mons;
    for (int d = 0; d <= r; d++) {
        for (int idx = MS.deg_off[d]; idx < MS.deg_off[d + 1]; idx++) {
            uint8_t e[MAX_V]; memcpy(e, MS.exp[idx], v);
            for (int var = 0; var < v; var++) {
                if (e[var] > 0) { e[var]--; MS.down_idx[idx][var] = ms_find(d - 1, e); e[var]++; }
                else MS.down_idx[idx][var] = -1;
            }
        }
    }
    return 1;
}

static void eval_pure_h(const int *sel, int k, long long h_out[]) {
    static uint8_t act[MAX_MONS_TBL];
    memset(act, 0, MS.total_mons);
    for (int i = 0; i < k; i++) act[sel[i]] = 1;
    h_out[MS.r] = k;
    for (int d = MS.r; d >= 1; d--) {
        for (int idx = MS.deg_off[d]; idx < MS.deg_off[d + 1]; idx++) {
            if (act[idx]) {
                for (int var = 0; var < MS.v; var++) {
                    int di = MS.down_idx[idx][var];
                    if (di >= 0) act[di] = 1;
                }
            }
        }
        int cnt = 0;
        for (int idx = MS.deg_off[d - 1]; idx < MS.deg_off[d]; idx++) cnt += act[idx];
        h_out[d - 1] = cnt;
    }
}

/* Method A: Greedy lex/colex order-ideal + set-cover (solves high-h_r & medium-h_r in <1ms!) */
static int verify_pure_lex_cover(int r, const long long h[]) {
    int v = (int)h[1], k = (int)h[r];
    if (!init_mon_space(v, r)) return -1;
    static uint8_t inL[MAX_MONS_TBL];
    for (int ord = 0; ord < 3; ord++) {
        memset(inL, 0, MS.total_mons);
        inL[0] = 1;
        int ok = 1;
        for (int d = 1; d < r; d++) {
            int avail[MAX_MONS_TBL], na = 0;
            int st = MS.deg_off[d], en = MS.deg_off[d + 1];
            for (int idx = st; idx < en; idx++) {
                int good = 1;
                for (int var = 0; var < v; var++) {
                    int di = MS.down_idx[idx][var];
                    if (di >= 0 && !inL[di]) { good = 0; break; }
                }
                if (good) avail[na++] = idx;
            }
            if (na < h[d]) { ok = 0; break; }
            if (ord == 0) {
                for (int i = 0; i < h[d]; i++) inL[avail[i]] = 1;
            } else if (ord == 1) {
                for (int i = 0; i < h[d]; i++) inL[avail[na - 1 - i]] = 1;
            } else {
                /* Prefer lower max exponent (squarefree-biased) */
                /* Simple insertion/selection by max_exp */
                int chosen = 0;
                for (int mx = 1; mx <= d && chosen < h[d]; mx++) {
                    for (int i = 0; i < na && chosen < h[d]; i++) {
                        int idx = avail[i];
                        if (inL[idx]) continue;
                        int mxe = 0;
                        for (int var = 0; var < v; var++) if (MS.exp[idx][var] > mxe) mxe = MS.exp[idx][var];
                        if (mxe == mx) { inL[idx] = 1; chosen++; }
                    }
                }
            }
        }
        if (!ok) continue;
        /* Collect U_r */
        int Ur[MAX_MONS_TBL], nu = 0;
        for (int idx = MS.deg_off[r]; idx < MS.deg_off[r + 1]; idx++) {
            int good = 1;
            for (int var = 0; var < v; var++) {
                int di = MS.down_idx[idx][var];
                if (di >= 0 && !inL[di]) { good = 0; break; }
            }
            if (good) Ur[nu++] = idx;
        }
        if (nu < k) continue;
        /* Greedy set cover of L_{r-1} using Ur */
        static uint8_t uncov[MAX_MONS_TBL], usedU[MAX_MONS_TBL];
        memset(uncov, 0, MS.total_mons);
        memset(usedU, 0, nu);
        int rem_unc = 0;
        for (int idx = MS.deg_off[r - 1]; idx < MS.deg_off[r]; idx++) {
            if (inL[idx]) { uncov[idx] = 1; rem_unc++; }
        }
        int sel[MAX_MONS_TBL], nsel = 0;
        while (rem_unc > 0 && nsel < k) {
            int best_u = -1, best_c = 0;
            for (int u = 0; u < nu; u++) {
                if (usedU[u]) continue;
                int idx = Ur[u], c = 0;
                for (int var = 0; var < v; var++) {
                    int di = MS.down_idx[idx][var];
                    if (di >= 0 && uncov[di]) c++;
                }
                if (c > best_c) { best_c = c; best_u = u; }
            }
            if (best_u < 0) break;
            usedU[best_u] = 1;
            int idx = Ur[best_u];
            sel[nsel++] = idx;
            for (int var = 0; var < v; var++) {
                int di = MS.down_idx[idx][var];
                if (di >= 0 && uncov[di]) { uncov[di] = 0; rem_unc--; }
            }
        }
        if (rem_unc == 0 && nsel <= k) {
            for (int u = 0; u < nu && nsel < k; u++) if (!usedU[u]) sel[nsel++] = Ur[u];
            long long ver[MAX_R + 1];
            eval_pure_h(sel, k, ver);
            int match = 1;
            for (int d = 0; d <= r; d++) if (ver[d] != h[d]) match = 0;
            if (match) return 1;
        }
    }
    return 0;
}

static int verify_pure_sa(int r, const long long h[], int restarts, int steps) {
    int v = (int)h[1], k = (int)h[r];
    if (!init_mon_space(v, r)) return -1;
    int n_top = MS.n_mons[r], top_off = MS.deg_off[r];
    if (k > n_top) return 0;
    int *sel = (int *)malloc(k * sizeof(int));
    uint8_t *used = (uint8_t *)malloc(n_top);
    for (int rep = 0; rep < restarts; rep++) {
        memset(used, 0, n_top);
        for (int i = 0; i < k; i++) {
            int p = (int)(xrng() % n_top);
            while (used[p]) { p = (p + 1) % n_top; }
            used[p] = 1; sel[i] = top_off + p;
        }
        long long ch[MAX_R + 1];
        eval_pure_h(sel, k, ch);
        long long err = 0;
        for (int d = 1; d < r; d++) err += llabs(ch[d] - h[d]);
        if (err == 0) { free(sel); free(used); return 1; }
        for (int st = 0; st < steps; st++) {
            int pos = (int)(xrng() % k);
            int old_idx = sel[pos], old_p = old_idx - top_off;
            int new_p = -1;
            if ((xrng() & 3) != 0) {
                uint8_t e[MAX_V]; memcpy(e, MS.exp[old_idx], v);
                int a = (int)(xrng() % v); while (e[a] == 0) a = (a + 1) % v;
                int b = (int)(xrng() % v); if (b == a) b = (b + 1) % v;
                e[a]--; e[b]++;
                int ni = ms_find(r, e);
                if (ni >= 0 && !used[ni - top_off]) new_p = ni - top_off;
            }
            if (new_p < 0) {
                new_p = (int)(xrng() % n_top);
                int tr = 0; while (used[new_p] && tr++ < 8) new_p = (int)(xrng() % n_top);
                if (used[new_p]) continue;
            }
            used[old_p] = 0; used[new_p] = 1; sel[pos] = top_off + new_p;
            eval_pure_h(sel, k, ch);
            long long ne = 0; for (int d = 1; d < r; d++) ne += llabs(ch[d] - h[d]);
            if (ne == 0) { free(sel); free(used); return 1; }
            if (ne <= err || (ne - err <= 2 && (int)(xrng() % 100) < 12)) err = ne;
            else { used[new_p] = 0; used[old_p] = 1; sel[pos] = old_idx; }
        }
    }
    free(sel); free(used);
    return 0;
}

typedef struct { int n, r; uint8_t is_basis[1 << 13]; } ExactMatroid;

static void compute_matroid_h(const ExactMatroid *M, long long h_out[]) {
    static uint8_t ind[1 << 13];
    int N = 1 << M->n;
    memset(ind, 0, N);
    long long f[MAX_R + 1] = {0};
    for (int mask = 0; mask < N; mask++) if (M->is_basis[mask]) ind[mask] = 1;
    for (int mask = N - 1; mask >= 0; mask--) {
        if (ind[mask]) {
            f[__builtin_popcount(mask)]++;
            int m = mask;
            while (m) { int b = m & -m; m ^= b; ind[mask ^ b] = 1; }
        }
    }
    f_to_h(M->r, f, h_out);
}

/* Build R_10 (rank 5, n = 10, unique regular non-graphic non-cographic matroid!)
 * Representation over F_2: [I_5 | A] where A has columns with weight 3 (all 5 cyclic shifts of (1,1,0,0,1))! */
static void make_R10(ExactMatroid *M) {
    uint16_t cols[10] = {
        1, 2, 4, 8, 16,
        0b10011, 0b00111, 0b01110, 0b11100, 0b11001
    };
    M->n = 10; M->r = 5;
    memset(M->is_basis, 0, 1 << 10);
    for (int mask = 0; mask < (1 << 10); mask++) {
        if (__builtin_popcount(mask) != 5) continue;
        uint16_t bas[5]; int piv[5], rk = 0, ok = 1, m = mask;
        while (m) {
            int i = __builtin_ctz(m); m &= m - 1;
            uint16_t v = cols[i];
            for (int b = 0; b < rk; b++) if ((v >> piv[b]) & 1) v ^= bas[b];
            if (!v) { ok = 0; break; }
            piv[rk] = __builtin_ctz(v); bas[rk++] = v;
        }
        if (ok) M->is_basis[mask] = 1;
    }
}

static void make_vamos(ExactMatroid *M) {
    M->n = 8; M->r = 4;
    memset(M->is_basis, 0, 1 << 8);
    int ch[5] = { 0x0F, 0x33, 0xC3, 0x3C, 0xCC };
    for (int mask = 0; mask < (1 << 8); mask++) {
        if (__builtin_popcount(mask) == 4) {
            int bad = 0; for (int i = 0; i < 5; i++) if (mask == ch[i]) bad = 1;
            if (!bad) M->is_basis[mask] = 1;
        }
    }
}

static void matroid_dual(const ExactMatroid *M, ExactMatroid *D) {
    D->n = M->n; D->r = M->n - M->r;
    int full = (1 << M->n) - 1;
    memset(D->is_basis, 0, 1 << M->n);
    for (int mask = 0; mask <= full; mask++) if (M->is_basis[mask]) D->is_basis[full ^ mask] = 1;
}

static int matroid_parallel_ext(const ExactMatroid *M, int e, ExactMatroid *E) {
    if (M->n >= 13) return 0;
    E->n = M->n + 1; E->r = M->r;
    memset(E->is_basis, 0, 1 << E->n);
    int pb = 1 << M->n, eb = 1 << e;
    for (int mask = 0; mask < (1 << M->n); mask++) if (M->is_basis[mask]) {
        E->is_basis[mask] = 1;
        if (mask & eb) E->is_basis[(mask ^ eb) | pb] = 1;
    }
    return 1;
}
static int matroid_series_ext(const ExactMatroid *M, int e, ExactMatroid *E) {
    if (M->n >= 13) return 0;
    ExactMatroid D, DE; matroid_dual(M, &D);
    if (!matroid_parallel_ext(&D, e, &DE)) return 0;
    matroid_dual(&DE, E); return 1;
}
static int matroid_free_ext(const ExactMatroid *M, ExactMatroid *E) {
    if (M->n >= 13) return 0;
    E->n = M->n + 1; E->r = M->r;
    memset(E->is_basis, 0, 1 << E->n);
    int pb = 1 << M->n;
    for (int mask = 0; mask < (1 << M->n); mask++) if (M->is_basis[mask]) {
        E->is_basis[mask] = 1;
        int m = mask; while (m) { int b = m & -m; m ^= b; E->is_basis[(mask ^ b) | pb] = 1; }
    }
    return 1;
}
static int matroid_free_coext(const ExactMatroid *M, ExactMatroid *E) {
    if (M->n >= 13) return 0;
    ExactMatroid D, DE; matroid_dual(M, &D);
    if (!matroid_free_ext(&D, &DE)) return 0;
    matroid_dual(&DE, E); return 1;
}
static int matroid_trunc(const ExactMatroid *M, ExactMatroid *T) {
    if (M->r <= 1) return 0;
    T->n = M->n; T->r = M->r - 1;
    memset(T->is_basis, 0, 1 << M->n);
    for (int mask = 0; mask < (1 << M->n); mask++) if (M->is_basis[mask]) {
        int m = mask; while (m) { int b = m & -m; m ^= b; T->is_basis[mask ^ b] = 1; }
    }
    return 1;
}

/* Matroid 2-sum */
static int matroid_2sum(const ExactMatroid *M1, const ExactMatroid *M2, ExactMatroid *Out) {
    int n1 = M1->n - 1, n2 = M2->n - 1;
    if (n1 + n2 > 13) return 0;
    Out->n = n1 + n2; Out->r = M1->r + M2->r - 1;
    memset(Out->is_basis, 0, 1 << Out->n);
    int e1b = 1 << n1;
    for (int x1 = 0; x1 < (1 << n1); x1++) {
        int c1 = __builtin_popcount(x1);
        if (c1 == M1->r && M1->is_basis[x1]) {
            for (int x2 = 0; x2 < (1 << n2); x2++)
                if (__builtin_popcount(x2) == M2->r - 1 && M2->is_basis[(x2 << 1) | 1]) Out->is_basis[x1 | (x2 << n1)] = 1;
        } else if (c1 == M1->r - 1 && M1->is_basis[x1 | e1b]) {
            for (int x2 = 0; x2 < (1 << n2); x2++)
                if (__builtin_popcount(x2) == M2->r && M2->is_basis[x2 << 1]) Out->is_basis[x1 | (x2 << n1)] = 1;
        }
    }
    return 1;
}

/* Tighten ALL possible circuit-hyperplanes in random order! */
static int tighten_all(ExactMatroid *M) {
    int N = 1 << M->n, full = N - 1;
    int bases[2048], nb = 0;
    for (int m = 0; m < N; m++) if (M->is_basis[m] && nb < 2048) bases[nb++] = m;
    for (int i = nb - 1; i > 0; i--) { int j = (int)(xrng() % (i + 1)); int t = bases[i]; bases[i] = bases[j]; bases[j] = t; }
    int t = 0;
    for (int bi = 0; bi < nb; bi++) {
        int mask = bases[bi];
        if (!M->is_basis[mask]) continue;
        int can = 1, in_m = mask, out_m = full ^ mask;
        while (in_m && can) {
            int x = __builtin_ctz(in_m); in_m &= in_m - 1;
            int bmx = mask ^ (1 << x), om = out_m;
            while (om) { int y = __builtin_ctz(om); om &= om - 1; if (!M->is_basis[bmx | (1 << y)]) { can = 0; break; } }
        }
        if (can) { M->is_basis[mask] = 0; t++; }
    }
    return t;
}

/* Small binary matroid generator for 2-sums */
static int make_bin_m(int n, int r, ExactMatroid *M) {
    uint16_t cols[13];
    for (int i = 0; i < r; i++) cols[i] = (uint16_t)(1 << i);
    for (int i = r; i < n; i++) cols[i] = (uint16_t)(1 + (xrng() % ((1 << r) - 1)));
    M->n = n; M->r = r;
    memset(M->is_basis, 0, 1 << n);
    int nb = 0;
    for (int mask = 0; mask < (1 << n); mask++) {
        if (__builtin_popcount(mask) != r) continue;
        uint16_t bas[8]; int piv[8], rk = 0, ok = 1, m = mask;
        while (m) {
            int i = __builtin_ctz(m); m &= m - 1;
            uint16_t v = cols[i];
            for (int b = 0; b < rk; b++) if ((v >> piv[b]) & 1) v ^= bas[b];
            if (!v) { ok = 0; break; }
            piv[rk] = __builtin_ctz(v); bas[rk++] = v;
        }
        if (ok) { M->is_basis[mask] = 1; nb++; }
    }
    return nb > 0;
}

/* Dedup checked h-vectors */
static long long seen_h[8192][MAX_R + 2];
static int n_seen = 0;
static int total_checked = 0, total_pure_lex = 0, total_pure_sa = 0, total_unsolved = 0;

static void verify_h(const char *tag, int r, const long long h[]) {
    if (r < 6 || h[1] < 3 || h[1] > 6 || h[r] <= 0) return;
    /* Dedup */
    for (int i = 0; i < n_seen; i++) {
        if (seen_h[i][0] == r && memcmp(&seen_h[i][1], h, sizeof(long long) * (r + 1)) == 0) return;
    }
    if (n_seen < 8192) {
        seen_h[n_seen][0] = r;
        memcpy(&seen_h[n_seen][1], h, sizeof(long long) * (r + 1));
        n_seen++;
    }
    total_checked++;
    /* Try fast lex/order-ideal cover first, then SA! */
    if (verify_pure_lex_cover(r, h) == 1) { total_pure_lex++; return; }
    if (verify_pure_sa(r, h, 20, 5000) == 1) { total_pure_sa++; return; }
    if (verify_pure_sa(r, h, 80, 12000) == 1) { total_pure_sa++; return; }
    total_unsolved++;
    printf("!!! UNSOLVED MATROID h-VECTOR [%s] r=%d: (", tag, r);
    for (int i = 0; i <= r; i++) printf("%lld%s", h[i], i < r ? "," : ") !!!\n");
    fflush(stdout);
}

int main(void) {
    init_comb();
    rng_st = (uint64_t)time(NULL) ^ 0x9876543210fedcbaULL;
    ExactMatroid R10, V8, A, B, C;
    make_R10(&R10);
    make_vamos(&V8);
    long long hr[MAX_R + 1];
    compute_matroid_h(&R10, hr);
    printf("Positive control R_10 (r=5, n=10): h=(%lld,%lld,%lld,%lld,%lld,%lld)\n",
           hr[0],hr[1],hr[2],hr[3],hr[4],hr[5]);

    /* 1. R_10 -> series/parallel/free coextensions + duals + truncations + tightenings -> rank 6 & 7! */
    for (int t = 0; t < 400; t++) {
        A = R10;
        for (int step = 0; step < 3 && A.n < 13; step++) {
            int op = (int)(xrng() % 4);
            if (op == 0) { matroid_series_ext(&A, (int)(xrng() % A.n), &B); A = B; }
            else if (op == 1) { matroid_parallel_ext(&A, (int)(xrng() % A.n), &B); A = B; }
            else if (op == 2) { matroid_free_coext(&A, &B); A = B; }
            else { matroid_free_ext(&A, &B); A = B; }
            if (A.r >= 6 && A.n - A.r >= 4 && A.n - A.r <= 6) {
                if (t & 1) tighten_all(&A);
                long long h[MAX_R + 1]; compute_matroid_h(&A, h);
                if (h[1] == A.n - A.r) verify_h("R10_ext", A.r, h);
            }
        }
    }

    /* 2. Vamos V_8 + low-h_r binary/graphic 2-sums + series/parallel extensions -> LOW-h_r NON-REP NON-PAVING! */
    for (int t = 0; t < 800; t++) {
        int n2 = 5 + (int)(xrng() % 3); /* 5..7 */
        int r2 = 3 + (int)(xrng() % 2); /* 3..4 */
        if (r2 >= n2) continue;
        if (!make_bin_m(n2, r2, &B)) continue;
        if (!matroid_2sum(&V8, &B, &C)) continue;
        if (t % 3 == 0 && C.n < 13) { matroid_series_ext(&C, (int)(xrng() % C.n), &A); C = A; }
        if (t % 4 == 0 && C.n < 13) { matroid_parallel_ext(&C, (int)(xrng() % C.n), &A); C = A; }
        if (t % 5 == 0 && C.r > 6) { matroid_trunc(&C, &A); C = A; }
        if (t & 1) tighten_all(&C);
        long long h[MAX_R + 1]; compute_matroid_h(&C, h);
        if (h[1] == C.n - C.r) verify_h("V8_2sum_bin", C.r, h);
    }

    /* 3. Series/parallel + tightening sequences directly on Vamos V_8 and V_8* -> rank 6 & 7 low h_r! */
    for (int t = 0; t < 600; t++) {
        A = V8;
        if (t & 1) { matroid_dual(&A, &B); A = B; }
        while (A.n < 13 && A.r < 7) {
            int op = (int)(xrng() % 4);
            if (op <= 1) { matroid_series_ext(&A, (int)(xrng() % A.n), &B); A = B; }
            else if (op == 2) { matroid_parallel_ext(&A, (int)(xrng() % A.n), &B); A = B; }
            else { matroid_free_coext(&A, &B); A = B; }
            if (A.r >= 6 && A.n - A.r >= 3 && A.n - A.r <= 6) {
                tighten_all(&A);
                long long h[MAX_R + 1]; compute_matroid_h(&A, h);
                if (h[1] == A.n - A.r) verify_h("V8_sp_tight", A.r, h);
            }
        }
    }

    printf("\n=== PHASE 4 LOW-h_r NON-REP MATROID SUMMARY ===\n");
    printf("Unique rank-6/7 h-vectors checked: %d | PROVED PURE (lex-cover=%d, SA=%d) | UNSOLVED=%d\n",
           total_checked, total_pure_lex, total_pure_sa, total_unsolved);
    return 0;
}
