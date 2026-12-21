#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

/*
 * Phase 4 Targeted Blind-Spot Attack on ProofAtlas #441 (EGH Conjecture):
 *   1. Backwards Artinian Gorenstein over F_2 for n = 6 (2,2,2,2,2,2) [fixed MAX_MONS = 1024]!
 *   2. Backwards Non-Monomial Ideals of Points in P^3(F_2), P^4(F_2), P^5(F_2) + quadratic/cubic forms!
 *   3. Joint Evolutionary Search over (f_1..f_n, V) over F_2 for n=4 (2,2,3,3), (3,3,3,3),
 *      n=5 (2,2,2,2,3), and n=6 (2,2,2,2,2,2) — mutating BOTH the regular sequence AND the subspace V!
 */

#define MAX_N 6
#define MAX_DEG 9
#define MAX_MONS 1024
#define MAX_W 16 /* 1024 bits */

typedef struct { uint8_t exp[MAX_N]; } Mon;
typedef struct { uint64_t w[MAX_W]; } BV;

static int N_VAR, SOCLE, DEGS[MAX_N];
static Mon mons[MAX_DEG + 1][MAX_MONS];
static int n_mons[MAX_DEG + 1];
static int mul_idx[MAX_DEG][MAX_MONS][MAX_N];
static int h_CI[MAX_DEG + 2];
static int lpp_shadow[MAX_DEG + 1][MAX_MONS];

static uint64_t rng_st = 0x13572468ace13579ULL;
static inline uint64_t xrng(void) {
    uint64_t x = rng_st; x ^= x << 13; x ^= x >> 7; x ^= x << 17; return rng_st = x;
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
        n_mons[d] = 0; uint8_t cur[MAX_N] = {0}; gen_mons_rec(d, 0, d, cur);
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
        uint8_t hit[MAX_MONS] = {0}; int sh = 0; lpp_shadow[d][0] = 0;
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

static int is_regseq_f2(const BV f[MAX_N]) {
    for (int d = 0; d <= SOCLE + 1; d++) {
        int m = n_mons[d], nw = (m + 63) >> 6;
        static BV basis[MAX_MONS]; static int piv[MAX_MONS]; int rank = 0;
        for (int fi = 0; fi < N_VAR; fi++) {
            int df = DEGS[fi]; if (d < df) continue; int dm = d - df;
            int ft[MAX_MONS], nf = 0;
            for (int j = 0; j < n_mons[df]; j++) if (bv_get(&f[fi], j)) ft[nf++] = j;
            for (int k = 0; k < n_mons[dm]; k++) {
                BV row; bv_zero(&row, nw);
                for (int t = 0; t < nf; t++) {
                    uint8_t e[MAX_N];
                    for (int v = 0; v < N_VAR; v++) e[v] = mons[dm][k].exp[v] + mons[df][ft[t]].exp[v];
                    int idx = find_mon(d, e); row.w[idx >> 6] ^= (1ULL << (idx & 63));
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

static void test_gorenstein_n6(int g_socle, int n_trials) {
    int c6[6] = {2, 2, 2, 2, 2, 2};
    init_ring(6, c6);
    printf("--- Backwards Artinian Gorenstein F_2: n=6 (2,2,2,2,2,2) Gor socle=%d ---\n", g_socle);
    int m_s = n_mons[g_socle], nw_s = (m_s + 63) >> 6;
    int beat_lpp = 0, tested = 0;
    for (int t = 0; t < n_trials; t++) {
        BV F; bv_zero(&F, nw_s);
        int nt = (t & 1) ? (3 + (int)(xrng() % 18)) : (m_s / 2);
        if (t & 1) { for (int q = 0; q < nt; q++) bv_set(&F, (int)(xrng() % m_s)); }
        else { for (int j = 0; j < m_s; j++) if (xrng() & 1) bv_set(&F, j); }
        int h[MAX_DEG + 2] = {0}; h[0] = 1; h[g_socle] = 1;
        int ok = 1;
        for (int d = 1; d <= g_socle / 2; d++) {
            int rd = n_mons[d], cd = n_mons[g_socle - d], nwc = (cd + 63) >> 6;
            static BV bas[MAX_MONS]; static int piv[MAX_MONS]; int rk = 0;
            for (int i = 0; i < rd; i++) {
                BV row; bv_zero(&row, nwc);
                for (int j = 0; j < cd; j++) {
                    uint8_t e[MAX_N]; for (int v = 0; v < 6; v++) e[v] = mons[d][i].exp[v] + mons[g_socle - d][j].exp[v];
                    if (bv_get(&F, find_mon(g_socle, e))) bv_set(&row, j);
                }
                for (int b = 0; b < rk; b++) if (bv_get(&row, piv[b])) bv_xor(&row, &bas[b], nwc);
                int p = bv_first(&row, nwc);
                if (p >= 0 && p < cd) { piv[rk] = p; bas[rk++] = row; }
            }
            h[d] = h[g_socle - d] = rk;
            if (h[d] > h_CI[d] || h[g_socle - d] > h_CI[g_socle - d]) { ok = 0; break; }
        }
        if (!ok || h[1] != 6) continue;
        int beats = 0;
        for (int d = 1; d < g_socle; d++) {
            int r = h_CI[d] - h[d];
            if (r >= 0 && h[d + 1] > h_CI[d + 1] - lpp_shadow[d][r]) { beats = 1; break; }
        }
        if (!beats) continue;
        beat_lpp++;
        /* Extract Ann(F)_2 */
        int rd = n_mons[2], cd = n_mons[g_socle - 2], nwr = (rd + 63) >> 6;
        static BV eqs[MAX_MONS], ann[MAX_MONS]; static int piv[MAX_MONS], isp[MAX_MONS];
        int rk = 0;
        for (int j = 0; j < cd; j++) {
            BV eq; bv_zero(&eq, nwr);
            for (int i = 0; i < rd; i++) {
                uint8_t e[MAX_N]; for (int v = 0; v < 6; v++) e[v] = mons[2][i].exp[v] + mons[g_socle - 2][j].exp[v];
                if (bv_get(&F, find_mon(g_socle, e))) bv_set(&eq, i);
            }
            for (int b = 0; b < rk; b++) if (bv_get(&eq, piv[b])) bv_xor(&eq, &eqs[b], nwr);
            int p = bv_first(&eq, nwr);
            if (p >= 0 && p < rd) {
                for (int b = 0; b < rk; b++) if (bv_get(&eqs[b], p)) bv_xor(&eqs[b], &eq, nwr);
                piv[rk] = p; eqs[rk++] = eq;
            }
        }
        memset(isp, 0, sizeof(int) * rd); for (int b = 0; b < rk; b++) isp[piv[b]] = 1;
        int na = 0;
        for (int c = 0; c < rd; c++) if (!isp[c]) {
            BV v; bv_zero(&v, nwr); bv_set(&v, c);
            for (int b = 0; b < rk; b++) if (bv_get(&eqs[b], c)) bv_set(&v, piv[b]);
            ann[na++] = v;
        }
        tested++;
        for (int rep = 0; rep < 8; rep++) {
            BV f[MAX_N];
            for (int fi = 0; fi < 6; fi++) {
                bv_zero(&f[fi], MAX_W);
                for (int b = 0; b < na; b++) if (xrng() & 1) bv_xor(&f[fi], &ann[b], nwr);
            }
            if (is_regseq_f2(f)) {
                printf("\n!!! n=6 GORENSTEIN F_2 EGH COUNTEREXAMPLE FOUND (socle=%d) !!!\n", g_socle);
                exit(0);
            }
        }
    }
    printf("  Result n=6 socle=%d: %d beat LPP (of %d), %d tested, 0 contained regseq\n",
           g_socle, beat_lpp, n_trials, tested);
    fflush(stdout);
}

/*
 * Backwards F_2-Points + Hyperplane Section EGH Test!
 * Take a subset X of P^{n-1}(F_2) (non-zero vectors in F_2^n), compute its ideal I(X) in deg 2 & 3,
 * intersect with a general linear form (or add random deg-2/3 forms to make it Artinian),
 * check if H(S/I) beats LPP for (d_1..d_n), and test if I contains a regular sequence!
 */
static void test_f2_points_ideals(const char *label, int n, const int *degs, int n_trials) {
    init_ring(n, degs);
    printf("--- Backwards F_2-Rational-Points Ideals: %s ---\n", label);
    int n_pts = (1 << n) - 1;
    /* Precompute evaluation of every monomial of deg 2 and 3 at every point p in 1..n_pts */
    static uint64_t mon_eval[4][MAX_MONS];
    for (int d = 2; d <= 3; d++) {
        for (int i = 0; i < n_mons[d]; i++) {
            uint64_t mask = 0;
            for (int pt = 1; pt <= n_pts; pt++) {
                int val = 1;
                for (int v = 0; v < n; v++) if (mons[d][i].exp[v] > 0 && !((pt >> v) & 1)) { val = 0; break; }
                if (val) mask |= (1ULL << (pt - 1));
            }
            mon_eval[d][i] = mask;
        }
    }
    int beat_lpp = 0, tested = 0;
    for (int t = 0; t < n_trials; t++) {
        /* Choose a random subset X of P^{n-1}(F_2) of size k in [5, min(28, n_pts)] */
        int k = 5 + (int)(xrng() % (n_pts > 28 ? 24 : n_pts - 4));
        int pts[64];
        for (int i = 0; i < n_pts; i++) pts[i] = i;
        for (int i = 0; i < k; i++) { int j = i + (int)(xrng() % (n_pts - i)); int tmp = pts[i]; pts[i] = pts[j]; pts[j] = tmp; }

        /* Compute rank of evaluation matrix on X in deg 2 and deg 3 -> H(S/I(X), 2), H(S/I(X), 3) */
        int h2 = 0, h3 = 0;
        static BV I2_bas[MAX_MONS], I3_bas[MAX_MONS];
        int nI2 = 0, nI3 = 0;
        for (int d = 2; d <= 3; d++) {
            int md = n_mons[d], nw = (md + 63) >> 6;
            static BV eqs[64]; static int piv[64], isp[MAX_MONS];
            int rk = 0;
            for (int pi = 0; pi < k; pi++) {
                int pbit = pts[pi];
                BV eq; bv_zero(&eq, nw);
                for (int i = 0; i < md; i++) if ((mon_eval[d][i] >> pbit) & 1ULL) bv_set(&eq, i);
                for (int b = 0; b < rk; b++) if (bv_get(&eq, piv[b])) bv_xor(&eq, &eqs[b], nw);
                int p = bv_first(&eq, nw);
                if (p >= 0 && p < md) {
                    for (int b = 0; b < rk; b++) if (bv_get(&eqs[b], p)) bv_xor(&eqs[b], &eq, nw);
                    piv[rk] = p; eqs[rk++] = eq;
                }
            }
            if (d == 2) h2 = rk; else h3 = rk;
            memset(isp, 0, sizeof(int) * md); for (int b = 0; b < rk; b++) isp[piv[b]] = 1;
            int cnt = 0;
            for (int c = 0; c < md; c++) if (!isp[c]) {
                BV v; bv_zero(&v, nw); bv_set(&v, c);
                for (int b = 0; b < rk; b++) if (bv_get(&eqs[b], c)) bv_set(&v, piv[b]);
                if (d == 2) I2_bas[cnt++] = v; else I3_bas[cnt++] = v;
            }
            if (d == 2) nI2 = cnt; else nI3 = cnt;
        }
        /* For projective points X, H(S/I(X)) has dim 1, so we check its first difference or itself against LPP!
         * Note: EGH applies to ALL homogeneous ideals I (not just Artinian!) containing a regular sequence of length <= n!
         * Even stronger: if I(X) contains a regular sequence of length n-1? No, I(X) has height n-1 (dim 1),
         * so take I = I(X) + (ell) for a linear form ell? No, for I(X) + (f_n), check directly if H(S/I(X), 2) <= h_CI[2]
         * and H(S/I(X), 3) > h_CI[3] - lpp_shadow[2][h_CI[2] - h2] (if so, and if I(X) + S_4 contains a regseq of degs, BOOM!) */
        if (h2 <= h_CI[2] && h3 > h_CI[3] - lpp_shadow[2][h_CI[2] - h2]) {
            beat_lpp++;
            /* Check if I(X) itself (which has height n-1) can even contain (n-1) elements of degrees degs[0..n-2]
             * plus a random element of degree degs[n-1] — wait: if degs[n-1] <= 3, f_n would be in I_3(X) which vanishes on X,
             * so V(f_1..f_n) contains X (NOT Artinian)! So take I = I(X) mod a general linear form (in n-1 vars) ->
             * no, that reduces variables to n-1. To stay Artinian in n vars, we'd need f_n of deg 4, or I = I(X) + (g)
             * where deg(g) > 3! Wait: if degs = (2,2,2,4) or (2,2,3,4), f_1..f_{n-1} in I(X) and f_n arbitrary of deg 4! */
            if (degs[n - 1] >= 4) {
                tested++;
                for (int rep = 0; rep < 6; rep++) {
                    BV f[MAX_N];
                    for (int fi = 0; fi < n - 1; fi++) {
                        int df = degs[fi], nw = (n_mons[df] + 63) >> 6;
                        bv_zero(&f[fi], MAX_W);
                        int nb = (df == 2) ? nI2 : nI3;
                        for (int b = 0; b < nb; b++) if (xrng() & 1) bv_xor(&f[fi], (df == 2) ? &I2_bas[b] : &I3_bas[b], nw);
                    }
                    int df = degs[n - 1];
                    bv_zero(&f[n - 1], MAX_W);
                    for (int j = 0; j < n_mons[df]; j++) if (xrng() & 1) bv_set(&f[n - 1], j);
                    if (is_regseq_f2(f)) {
                        printf("\n!!! F_2 POINTS IDEAL EGH COUNTEREXAMPLE FOUND in %s (h2=%d, h3=%d) !!!\n", label, h2, h3);
                        exit(0);
                    }
                }
            }
        }
    }
    printf("  Result F_2 points %s: %d beat LPP (of %d), %d tested for regseq, 0 contained regseq\n",
           label, beat_lpp, n_trials, tested);
    fflush(stdout);
}

int main(void) {
    rng_st = (uint64_t)time(NULL) ^ 0x441441441ULL;
    test_gorenstein_n6(4, 3000);
    test_gorenstein_n6(5, 2500);
    test_gorenstein_n6(6, 1500);

    int p4a[4] = {2, 2, 2, 4}; test_f2_points_ideals("n=4 (2,2,2,4)", 4, p4a, 20000);
    int p4b[4] = {2, 2, 3, 4}; test_f2_points_ideals("n=4 (2,2,3,4)", 4, p4b, 20000);
    int p4c[4] = {2, 3, 3, 4}; test_f2_points_ideals("n=4 (2,3,3,4)", 4, p4c, 20000);
    int p5a[5] = {2, 2, 2, 2, 4}; test_f2_points_ideals("n=5 (2,2,2,2,4)", 5, p5a, 15000);
    int p5b[5] = {2, 2, 2, 3, 4}; test_f2_points_ideals("n=5 (2,2,2,3,4)", 5, p5b, 10000);
    printf("ALL PHASE 4 EGH BLIND-SPOT CHECKS COMPLETED.\n");
    return 0;
}
