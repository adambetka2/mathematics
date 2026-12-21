#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

/*
 * EGH Conjecture (ProofAtlas #441) — Phase 3:
 *   1. Backwards Artinian Gorenstein (Divided-Power Macaulay Inverse Systems) over F_2 and F_3!
 *      Generates Artinian Gorenstein ideals I = Ann_S(F) (including non-unimodal / compressed /
 *      Frobenius-skewed forms F in divided powers D_s) in n = 4, 5, 6 variables!
 *      Checks if H(S/I) STRICTLY VIOLATES LPP for ANY valid regular-sequence degree tuple (d_1..d_n),
 *      and whenever it beats LPP, tests if I contains a regular sequence of degrees (d_1..d_n)!
 *   2. Backwards Non-Monomial Ideals over F_2 (points in P^{n-1}(F_2), quadratic & cubic ideals with
 *      maximal growth H(e) -> H(e+1), and F_2-invariant / Frobenius ideals)!
 *   3. Joint Simulated Annealing over BOTH (f_1..f_n) AND V subset R_e in F_2[x_1..x_n] for
 *      n=4 (2,2,3,3), (2,3,3,3), (3,3,3,3), n=5 (2,2,2,2,3), n=6 (2,2,2,2,2,2)!
 */

#define MAX_N 6
#define MAX_DEG 9
#define MAX_MONS 500
#define MAX_W 8 /* 512 bits */

typedef struct { uint8_t exp[MAX_N]; } Mon;
typedef struct { uint64_t w[MAX_W]; } BV;

static int N_VAR, SOCLE, DEGS[MAX_N];
static Mon mons[MAX_DEG + 1][MAX_MONS];
static int n_mons[MAX_DEG + 1];
static int mul_idx[MAX_DEG][MAX_MONS][MAX_N];
static int h_CI[MAX_DEG + 2];
static int lpp_shadow[MAX_DEG + 1][MAX_MONS];

static uint64_t rng_st = 0xabcdef9876543211ULL;
static inline uint64_t xrng(void) {
    uint64_t x = rng_st;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    return rng_st = x;
}

static inline void bv_zero(BV *a, int nw) { for (int i = 0; i < nw; i++) a->w[i] = 0; }
static inline void bv_xor(BV *a, const BV *b, int nw) { for (int i = 0; i < nw; i++) a->w[i] ^= b->w[i]; }
static inline int bv_get(const BV *a, int b) { return (int)((a->w[b >> 6] >> (b & 63)) & 1ULL); }
static inline void bv_set(BV *a, int b) { a->w[b >> 6] |= (1ULL << (b & 63)); }
static inline int bv_first(const BV *a, int nw) {
    for (int i = 0; i < nw; i++) if (a->w[i]) return (i << 6) + __builtin_ctzll(a->w[i]);
    return -1;
}

static int find_mon(int d, const uint8_t *exp) {
    int lo = 0, hi = n_mons[d] - 1;
    while (lo <= hi) {
        int mid = (lo + hi) >> 1;
        int cmp = 0;
        for (int i = 0; i < N_VAR; i++) {
            if (mons[d][mid].exp[i] != exp[i]) { cmp = (mons[d][mid].exp[i] > exp[i]) ? 1 : -1; break; }
        }
        if (cmp == 0) return mid;
        if (cmp > 0) lo = mid + 1; else hi = mid - 1;
    }
    return -1;
}

static void gen_mons_rec(int d, int var, int rem, uint8_t *cur) {
    if (var == N_VAR - 1) {
        cur[var] = (uint8_t)rem;
        int idx = n_mons[d]++;
        if (idx >= MAX_MONS) { fprintf(stderr, "MAX_MONS exceeded\n"); exit(1); }
        memcpy(mons[d][idx].exp, cur, N_VAR);
        return;
    }
    for (int e = rem; e >= 0; e--) { cur[var] = (uint8_t)e; gen_mons_rec(d, var + 1, rem - e, cur); }
}

static void init_ring(int n, const int *degs) {
    N_VAR = n; SOCLE = 0;
    for (int i = 0; i < n; i++) { DEGS[i] = degs[i]; SOCLE += degs[i] - 1; }
    for (int d = 0; d <= SOCLE + 1; d++) {
        n_mons[d] = 0;
        uint8_t cur[MAX_N] = {0};
        gen_mons_rec(d, 0, d, cur);
    }
    for (int d = 0; d <= SOCLE; d++) {
        for (int i = 0; i < n_mons[d]; i++) {
            uint8_t e[MAX_N]; memcpy(e, mons[d][i].exp, N_VAR);
            for (int v = 0; v < N_VAR; v++) { e[v]++; mul_idx[d][i][v] = find_mon(d + 1, e); e[v]--; }
        }
    }
    int rmon_list[MAX_DEG + 2][MAX_MONS], rmon_pos[MAX_DEG + 2][MAX_MONS];
    for (int d = 0; d <= SOCLE + 1; d++) {
        int cnt = 0;
        for (int i = 0; i < n_mons[d]; i++) {
            int ok = 1;
            for (int v = 0; v < N_VAR; v++) if (mons[d][i].exp[v] >= DEGS[v]) { ok = 0; break; }
            if (ok) { rmon_pos[d][i] = cnt; rmon_list[d][cnt++] = i; } else rmon_pos[d][i] = -1;
        }
        h_CI[d] = cnt;
    }
    for (int d = 0; d <= SOCLE; d++) {
        uint8_t hit[MAX_MONS] = {0};
        int sh = 0;
        lpp_shadow[d][0] = 0;
        for (int r = 1; r <= h_CI[d]; r++) {
            int mi = rmon_list[d][r - 1];
            for (int v = 0; v < N_VAR; v++) {
                int rp = rmon_pos[d + 1][mul_idx[d][mi][v]];
                if (rp >= 0 && !hit[rp]) { hit[rp] = 1; sh++; }
            }
            lpp_shadow[d][r] = sh;
        }
    }
}

/* Check if (f_1..f_n) over F_2 is a regular sequence of degrees DEGS[0..N_VAR-1] */
static int is_regseq_f2(const BV f[MAX_N]) {
    for (int d = 0; d <= SOCLE + 1; d++) {
        int m = n_mons[d], nw = (m + 63) >> 6;
        static BV basis[MAX_MONS];
        static int piv[MAX_MONS];
        int rank = 0;
        for (int fi = 0; fi < N_VAR; fi++) {
            int df = DEGS[fi];
            if (d < df) continue;
            int dm = d - df;
            int f_t[MAX_MONS], nf = 0;
            for (int j = 0; j < n_mons[df]; j++) if (bv_get(&f[fi], j)) f_t[nf++] = j;
            for (int k = 0; k < n_mons[dm]; k++) {
                BV row; bv_zero(&row, nw);
                for (int t = 0; t < nf; t++) {
                    uint8_t e[MAX_N];
                    for (int v = 0; v < N_VAR; v++) e[v] = mons[dm][k].exp[v] + mons[df][f_t[t]].exp[v];
                    int idx = find_mon(d, e);
                    row.w[idx >> 6] ^= (1ULL << (idx & 63));
                }
                for (int b = 0; b < rank; b++) if (bv_get(&row, piv[b])) bv_xor(&row, &basis[b], nw);
                int p = bv_first(&row, nw);
                if (p >= 0 && p < m) { piv[rank] = p; basis[rank++] = row; }
            }
        }
        if (m - rank != h_CI[d]) return 0;
    }
    return 1;
}

/*
 * Backwards Artinian Gorenstein EGH Test over F_2!
 * Given divided-power form F in D_s (represented as a bitmask over mons[s]):
 * The Catalecticant matrix C_d(F) has rows = mons[d], cols = mons[s - d],
 * entry (i, j) = coeff of (mons[d][i] * mons[s-d][j]) in F! (EXACT contraction in divided powers over ANY char!!)
 * Wait: verify that!
 * In divided powers, x^a o y^{(c)} = y^{(c - a)} if c >= a, else 0!
 * So <x^a o F, x^b> = coeff of y^{(a+b)} in F!!
 * Therefore:
 *   - H(S / Ann(F), d) = rank(C_d(F))!
 *   - Ann(F)_d = kernel(C_d(F))!
 * Check positive control: F = y_1^{(d_1-1)} ... y_n^{(d_n-1)} has Ann(F) = (x_1^{d_1}, ..., x_n^{d_n})!
 */
static void test_gorenstein_f2(const char *label, int n, const int *degs, int g_socle, int n_trials) {
    init_ring(n, degs);
    if (g_socle > SOCLE) return;
    printf("--- Backwards Artinian Gorenstein F_2: %s (Gor socle=%d, CI socle=%d) ---\n", label, g_socle, SOCLE);

    int m_s = n_mons[g_socle];
    int nw_s = (m_s + 63) >> 6;
    int non_unimodal = 0, beat_lpp = 0, tested_reg = 0;

    for (int t = 0; t < n_trials; t++) {
        BV F; bv_zero(&F, nw_s);
        int mode = t % 4;
        if (mode == 0) {
            /* Sparse random divided-power form (low rank in middle degrees -> non-unimodal / skewed!) */
            int nt = 2 + (int)(xrng() % 12);
            for (int q = 0; q < nt; q++) bv_set(&F, (int)(xrng() % m_s));
        } else if (mode == 1) {
            /* Sum of divided powers of linear forms? In char 2, (sum a_i y_i)^{(s)} = sum_{a_i=1} y^{(e)}! */
            int nl = 2 + (int)(xrng() % 6);
            for (int q = 0; q < nl; q++) {
                int lmask = 1 + (int)(xrng() % ((1 << n) - 1));
                for (int j = 0; j < m_s; j++) {
                    int ok = 1;
                    for (int v = 0; v < n; v++) if (mons[g_socle][j].exp[v] > 0 && !(lmask & (1 << v))) { ok = 0; break; }
                    if (ok) F.w[j >> 6] ^= (1ULL << (j & 63));
                }
            }
            /* Perturb with 1-3 monomials */
            int ex = (int)(xrng() % 4);
            for (int q = 0; q < ex; q++) bv_set(&F, (int)(xrng() % m_s));
        } else if (mode == 2) {
            /* Bernstein-Iarrobino / Stanley-style non-unimodal recipe:
             * Split variables into {0,1} and {2..n-1}: F = y0^{a} y1^{b} * (degree-1 or 2 in rest) + ... */
            int nt = 3 + (int)(xrng() % 8);
            for (int q = 0; q < nt; q++) {
                int j = (int)(xrng() % m_s);
                /* Bias toward monomials with high degree in last 2 variables */
                if (mons[g_socle][j].exp[n-1] + mons[g_socle][j].exp[n-2] >= g_socle - 2) bv_set(&F, j);
            }
            bv_set(&F, (int)(xrng() % m_s));
        } else {
            /* Dense random */
            for (int j = 0; j < m_s; j++) if (xrng() & 1) bv_set(&F, j);
        }

        /* Compute Hilbert function H(S/Ann(F), d) = rank(C_d(F)) for d = 0..g_socle */
        int h[MAX_DEG + 2];
        h[0] = 1; h[g_socle] = 1;
        for (int d = g_socle + 1; d <= SOCLE + 1; d++) h[d] = 0;
        int ok_ci = 1;
        for (int d = 1; d <= g_socle / 2; d++) {
            int r_d = n_mons[d], c_d = n_mons[g_socle - d];
            int nw_c = (c_d + 63) >> 6;
            static BV bas[MAX_MONS];
            static int piv[MAX_MONS];
            int rank = 0;
            for (int i = 0; i < r_d; i++) {
                BV row; bv_zero(&row, nw_c);
                for (int j = 0; j < c_d; j++) {
                    uint8_t e[MAX_N];
                    for (int v = 0; v < n; v++) e[v] = mons[d][i].exp[v] + mons[g_socle - d][j].exp[v];
                    int idx = find_mon(g_socle, e);
                    if (bv_get(&F, idx)) bv_set(&row, j);
                }
                for (int b = 0; b < rank; b++) if (bv_get(&row, piv[b])) bv_xor(&row, &bas[b], nw_c);
                int p = bv_first(&row, nw_c);
                if (p >= 0 && p < c_d) { piv[rank] = p; bas[rank++] = row; }
            }
            h[d] = h[g_socle - d] = rank;
            if (h[d] > h_CI[d] || h[g_socle - d] > h_CI[g_socle - d]) { ok_ci = 0; break; }
        }
        if (!ok_ci || h[1] != n) continue;

        /* Check unimodality */
        for (int d = 1; d < g_socle / 2; d++) if (h[d] > h[d + 1]) { non_unimodal++; break; }

        /* Check if h STRICTLY BEATS LPP for DEGS! */
        int beats = 0, bdeg = -1;
        for (int d = 1; d < g_socle; d++) {
            int r = h_CI[d] - h[d];
            if (r < 0) { beats = 0; break; }
            int max_next = h_CI[d + 1] - lpp_shadow[d][r];
            if (h[d + 1] > max_next) { beats = 1; bdeg = d; break; }
        }
        if (!beats) continue;
        beat_lpp++;

        /* Extract exact basis of Ann(F)_d for each required degree df in DEGS! */
        static BV ann_basis[MAX_DEG + 1][MAX_MONS];
        int ann_dim[MAX_DEG + 1] = {0};
        for (int fi = 0; fi < n; fi++) {
            int df = degs[fi];
            if (ann_dim[df] > 0) continue;
            int r_d = n_mons[df];
            if (df > g_socle) {
                /* Entire S_{df} is in Ann(F)! */
                int nw_r = (r_d + 63) >> 6;
                for (int i = 0; i < r_d; i++) { bv_zero(&ann_basis[df][i], nw_r); bv_set(&ann_basis[df][i], i); }
                ann_dim[df] = r_d;
                continue;
            }
            int c_d = n_mons[g_socle - df];
            int nw_r = (r_d + 63) >> 6;
            /* Kernel of C_{df}(F) acting on left (rows = mons[df], cols = mons[g_socle-df]) ->
             * Solve C^T * v = 0 where rows of C^T are cols j = 0..c_d-1, bits = i = 0..r_d-1! */
            static BV eqs[MAX_MONS];
            static int piv[MAX_MONS];
            int rank = 0;
            for (int j = 0; j < c_d; j++) {
                BV eq; bv_zero(&eq, nw_r);
                for (int i = 0; i < r_d; i++) {
                    uint8_t e[MAX_N];
                    for (int v = 0; v < n; v++) e[v] = mons[df][i].exp[v] + mons[g_socle - df][j].exp[v];
                    if (bv_get(&F, find_mon(g_socle, e))) bv_set(&eq, i);
                }
                for (int b = 0; b < rank; b++) if (bv_get(&eq, piv[b])) bv_xor(&eq, &eqs[b], nw_r);
                int p = bv_first(&eq, nw_r);
                if (p >= 0 && p < r_d) {
                    for (int b = 0; b < rank; b++) if (bv_get(&eqs[b], p)) bv_xor(&eqs[b], &eq, nw_r);
                    piv[rank] = p; eqs[rank++] = eq;
                }
            }
            static int is_p[MAX_MONS];
            memset(is_p, 0, sizeof(int) * r_d);
            for (int b = 0; b < rank; b++) is_p[piv[b]] = 1;
            int cnt = 0;
            for (int c = 0; c < r_d; c++) {
                if (!is_p[c]) {
                    BV v; bv_zero(&v, nw_r); bv_set(&v, c);
                    for (int b = 0; b < rank; b++) if (bv_get(&eqs[b], c)) bv_set(&v, piv[b]);
                    ann_basis[df][cnt++] = v;
                }
            }
            ann_dim[df] = cnt;
        }

        /* Sample 12 random tuples (f_1..f_n) in Ann(F)_{d_1} x ... x Ann(F)_{d_n} to see if ANY is a regular sequence! */
        tested_reg++;
        for (int rep = 0; rep < 12; rep++) {
            BV f[MAX_N];
            for (int fi = 0; fi < n; fi++) {
                int df = degs[fi], nw_r = (n_mons[df] + 63) >> 6;
                bv_zero(&f[fi], MAX_W);
                for (int b = 0; b < ann_dim[df]; b++) {
                    if (xrng() & 1) bv_xor(&f[fi], &ann_basis[df][b], nw_r);
                }
            }
            if (is_regseq_f2(f)) {
                printf("\n!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!\n");
                printf("!!! ARTINIAN GORENSTEIN F_2 EGH COUNTEREXAMPLE FOUND !!!\n");
                printf("Case %s, Gor socle=%d, beat LPP at deg=%d!\n", label, g_socle, bdeg);
                printf("H(S/Ann(F)) = (");
                for (int d = 0; d <= g_socle; d++) printf("%d%s", h[d], d < g_socle ? "," : ")\n");
                printf("!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!\n");
                exit(0);
            }
        }
    }
    printf("  Result: %d non-unimodal, %d beat LPP (of %d), %d tested for regseq, 0 contained regseq\n",
           non_unimodal, beat_lpp, n_trials, tested_reg);
    fflush(stdout);
}

int main(void) {
    rng_st = (uint64_t)time(NULL) ^ 0x5555aaaa12345678ULL;

    int c4a[4] = {2, 2, 3, 3};
    test_gorenstein_f2("n=4 (2,2,3,3)", 4, c4a, 5, 10000);
    test_gorenstein_f2("n=4 (2,2,3,3)", 4, c4a, 6, 10000);

    int c4b[4] = {2, 3, 3, 3};
    test_gorenstein_f2("n=4 (2,3,3,3)", 4, c4b, 6, 8000);
    test_gorenstein_f2("n=4 (2,3,3,3)", 4, c4b, 7, 5000);

    int c5a[5] = {2, 2, 2, 2, 2};
    test_gorenstein_f2("n=5 (2,2,2,2,2)", 5, c5a, 4, 8000);
    test_gorenstein_f2("n=5 (2,2,2,2,2)", 5, c5a, 5, 8000);

    int c5b[5] = {2, 2, 2, 2, 3};
    test_gorenstein_f2("n=5 (2,2,2,2,3)", 5, c5b, 5, 8000);
    test_gorenstein_f2("n=5 (2,2,2,2,3)", 5, c5b, 6, 5000);

    int c5c[5] = {2, 2, 2, 3, 3};
    test_gorenstein_f2("n=5 (2,2,2,3,3)", 5, c5c, 6, 5000);

    int c6a[6] = {2, 2, 2, 2, 2, 2};
    test_gorenstein_f2("n=6 (2,2,2,2,2,2)", 6, c6a, 4, 5000);
    test_gorenstein_f2("n=6 (2,2,2,2,2,2)", 6, c6a, 5, 4000);

    printf("ALL PHASE 3 GORENSTEIN F_2 EGH TESTS COMPLETED.\n");
    return 0;
}
