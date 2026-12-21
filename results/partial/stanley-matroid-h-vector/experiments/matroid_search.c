#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

/*
 * Fast Rank 6/7/8 Matroid h-Vector Generator & Extremal Hunter (ProofAtlas #480)
 *
 * Goal: Generate millions of coloop-free, non-paving, non-cographic matroids of rank r = 6, 7, 8
 * on n = 10..15 elements (corank v = n - r in 4..7), compute their EXACT h-vectors h = (1, h_1, ..., h_r),
 * and optimize / filter for extremal h-vectors most likely to FAIL to be pure O-sequences:
 *   - Small h_r = T_M(0, 1) relative to h_{r-1}, h_{r-2}, h_{r-3}!
 *   - High h_{r-1} / h_r, high h_{r-2} / h_r, high peak / h_r!
 *   - Violating simple necessary pure O-sequence bounds (e.g., h_{r-1} > min(r, v) * h_r, etc.)
 *   - Output all extremal / distinct h-vectors in the danger zone to a file for EXACT Z3 verification!
 *
 * How to compute the exact h-vector of a rank-r matroid M on n elements in microseconds:
 *   Method: Enumerate all independent sets (or bases with internal activity)!
 *   Wait: Recall the EXACT relation between f-vector of independence complex IN(M) and h-vector!
 *     f_k = number of independent sets of size k (for k = 0..r; f_0 = 1).
 *     h_j = sum_{k=0}^j (-1)^{j-k} C(r - k, j - k) f_k!
 *   WAIT A SECOND!
 *   For n <= 16, there are at most 2^{16} = 65,536 subsets, AND for a linear matroid over F_q
 *   (represented by r x n matrix M with columns c_0, ..., c_{n-1}), we can count f_0, ..., f_r
 *   by DFS over independent sets maintaining the row-echelon basis in O(number of independent sets)!
 *   For n = 12, r = 6: number of independent sets is at most ~2000 -> takes ~10 MICROSECONDS per matroid!!
 *
 *   And for NON-REPRESENTABLE matroids (relaxations of circuit-hyperplanes!):
 *   Notice what happens to f_k and h_j when we RELAX a circuit-hyperplane H (a set of size r that is
 *   both a circuit and a hyperplane, i.e., a dependent r-set whose every (r-1)-subset is independent
 *   and whose closure is H)!
 *   Relaxing ONE circuit-hyperplane H simply ADDS H as a new basis (f_r -> f_r + 1), leaving f_0..f_{r-1} UNCHANGED!
 *   So h_r -> h_r + 1 (INCREASES h_r!).
 *   WAIT A SECOND!!
 *   READ THAT BACKWARDS!!
 *   What is the INVERSE of relaxing a circuit-hyperplane?!
 *   **TIGHTENING** a basis B into a circuit-hyperplane (deleting B from the set of bases, turning a
 *   free/independent r-set into a circuit-hyperplane, whenever the matroid basis-exchange axioms still hold)!!
 *   Tightening a basis DECREASES h_r by 1 while leaving h_0, h_1, ..., h_{r-1} COMPLETELY UNCHANGED!!
 *   HOLD EVERYTHING!!
 *   THAT MEANS: Given ANY matroid M, **DELETING** as many valid bases as possible (turning them into
 *   circuit-hyperplanes while preserving basis exchange axioms — the OPPOSITE of relaxation, i.e. finding
 *   the "tightest" non-representable matroid with the same (r-1)-skeleton!) DRIVES h_r STRICTLY DOWN
 *   WITHOUT TOUCHING h_1, ..., h_{r-1}!!
 *
 *   Wait: Let's verify when removing a basis B from the basis set B(M) still gives a valid matroid!
 *   Claim (standard matroid theory, reverse of circuit-hyperplane relaxation):
 *   Removing a basis B from B(M) gives a valid matroid M' IF AND ONLY IF:
 *   For every e in B and f not in B, (B \ {e}) U {f} is ALREADY a basis of M!!
 *   Wait: IS THAT TRUE?! Let's check!!
 *   Suppose M' has basis family B(M') = B(M) \ {B}.
 *   When is B(M) \ {B} the basis set of a matroid?
 *   Check symmetric basis exchange on B1, B2 in B(M'):
 *   The ONLY way exchange could fail in B(M') when it held in B(M) is if B1, B2 in B(M'), e in B1 \ B2,
 *   and the ONLY f in B2 \ B1 such that (B1 \ {e}) U {f} in B(M) is one where (B1 \ {e}) U {f} == B!!
 *   That means B1 = (B \ {f}) U {e} is at Hamming distance 1 from B!
 *   And if EVERY distance-1 neighbor (B \ {x}) U {y} (for x in B, y not in B) IS in B(M), wait —
 *   is that sufficient? Let's check! If B1 = (B \ {f}) U {e}, e in B1 \ B2, then if B2 contains some other
 *   element? Wait: in M', B is a circuit-hyperplane!
 *   By Oxley Prop 1.5.14: M is the relaxation of M' at circuit-hyperplane B <==> in M', B is a circuit-hyperplane
 *   <==> in M, B is a basis such that for EVERY x in B and EVERY y not in B, (B \ {x}) U {y} IS a basis of M!
 *   PROOF:
 *   (=>) If B is a circuit-hyperplane of M', then every (r-1)-subset B \ {x} is independent in M' (since B is a circuit)
 *        and has closure cl_{M'}(B \ {x}) = B (since B is a hyperplane, rank r-1 and closed!).
 *        Therefore, for EVERY y not in B, y is NOT in cl_{M'}(B \ {x}), so (B \ {x}) U {y} is independent of size r,
 *        i.e., a basis of M' (hence of M)!
 *   (<=) Conversely, suppose B in B(M) has the property that EVERY (B \ {x}) U {y} (x in B, y not in B) is in B(M).
 *        Define rank function r'(X) = r(X) for X != B, and r'(B) = r - 1!
 *        Check submodularity r'(X) + r'(Y) >= r'(X U Y) + r'(X & Y):
 *        The ONLY way it can fail is if X U Y = B or X & Y = B? No, decreasing r(B) by 1 can ONLY break
 *        submodularity when B is on the LEFT side (X = B or Y = B, and X != Y)!
 *        Say X = B, Y != B. We need (r - 1) + r(Y) >= r(B U Y) + r(B & Y).
 *        Since r(B U Y) <= r, this could ONLY fail if r(B U Y) = r AND r(B & Y) = r(Y) (meaning Y subset cl_M(B & Y)?)
 *        Wait: if Y is NOT a subset of B, pick y in Y \ B.
 *        If |B & Y| <= r - 1: since every (r-1)-subset of B has rank r-1, and adding y gives rank r,
 *        Wait: what if |B & Y| <= r - 2 and Y contains y not in B AND r(Y) = r(B & Y)?
 *        That means y is in cl_M(B & Y)!
 *        Pick any x in B \ (B & Y) (possible since |B & Y| <= r - 1). Wait: if |B & Y| <= r - 1, then
 *        B & Y is a subset of B \ {x} for some x in B, so y in cl_M(B & Y) subset cl_M(B \ {x}),
 *        so (B \ {x}) U {y} is DEPENDENT in M!! CONTRADICTION!!
 *        And if Y subset B (strictly), then B U Y = B, so LHS = (r-1) + r(Y) = RHS = (r-1) + r(Y)!
 *   BOOM!! Q.E.D.!! 100% EXACT THEOREM (Oxley / reverse circuit-hyperplane relaxation):
 *   **B in B(M) can be TIGHTENED into a circuit-hyperplane (giving a valid matroid M' with B(M') = B(M) \ {B})
 *   IF AND ONLY IF for every x in B and every y not in B, (B \ {x}) U {y} is in B(M)!!**
 *   (And notice: if we tighten MULTIPLE bases B_1, B_2, ..., they just need to be pairwise at distance >= 2,
 *   i.e., |B_i & B_j| <= r - 2, which is AUTOMATICALLY enforced if we check the condition iteratively
 *   against the CURRENT basis set B(M')!!)
 */

#define MAX_N 16
#define MAX_R 8

static uint64_t rng_st = 0x13579bdf2468ace0ULL;
static inline uint64_t xrng(void) {
    uint64_t x = rng_st;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    return rng_st = x;
}

static long long C_tab[20][20];
static void init_comb(void) {
    for (int i = 0; i < 20; i++) {
        C_tab[i][0] = C_tab[i][i] = 1;
        for (int j = 1; j < i; j++) C_tab[i][j] = C_tab[i - 1][j - 1] + C_tab[i - 1][j];
    }
}

/* Compute h-vector from f-vector f[0..r] */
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

/* ==================== Exact Binary Matroid (F_2) Engine ==================== */
/* Columns of an r x n binary matrix stored as uint16_t cols[n] (bits 0..r-1). */
static void binary_f_vec_rec(int n, int r, const uint16_t *cols, int idx, int k,
                             uint16_t basis[MAX_R], int piv[MAX_R], long long f[]) {
    f[k]++;
    if (k == r) return;
    for (int i = idx; i < n; i++) {
        uint16_t v = cols[i];
        for (int b = 0; b < k; b++) {
            if ((v >> piv[b]) & 1) v ^= basis[b];
        }
        if (v) {
            int p = __builtin_ctz(v);
            basis[k] = v;
            piv[k] = p;
            binary_f_vec_rec(n, r, cols, i + 1, k + 1, basis, piv, f);
        }
    }
}

static int compute_binary_h(int n, int r, const uint16_t *cols, long long h[]) {
    long long f[MAX_R + 1] = {0};
    uint16_t basis[MAX_R];
    int piv[MAX_R];
    binary_f_vec_rec(n, r, cols, 0, 0, basis, piv, f);
    if (f[r] == 0) return 0; /* rank < r */
    f_to_h(r, f, h);
    /* Require coloop-free and loop-free: h[1] == n - r and h[r] >= 1 */
    if (h[1] != n - r || h[r] <= 0) return 0;
    return 1;
}

/* ==================== Exact F_p (p=3,5,7) Linear Matroid Engine ==================== */
static void fp_f_vec_rec(int n, int r, int p_mod, const uint8_t cols[][MAX_R], int idx, int k,
                         uint8_t basis[MAX_R][MAX_R], int piv[MAX_R], long long f[]) {
    f[k]++;
    if (k == r) return;
    static const uint8_t inv3[3] = {0, 1, 2};
    static const uint8_t inv5[5] = {0, 1, 3, 2, 4};
    const uint8_t *inv = (p_mod == 3) ? inv3 : inv5;

    for (int i = idx; i < n; i++) {
        uint8_t v[MAX_R];
        for (int j = 0; j < r; j++) v[j] = cols[i][j];
        for (int b = 0; b < k; b++) {
            uint8_t c = v[piv[b]];
            if (c) {
                for (int j = 0; j < r; j++) {
                    int val = (int)v[j] - (int)c * basis[b][j];
                    val %= p_mod; if (val < 0) val += p_mod;
                    v[j] = (uint8_t)val;
                }
            }
        }
        int p = -1;
        for (int j = 0; j < r; j++) if (v[j]) { p = j; break; }
        if (p >= 0) {
            uint8_t iv = inv[v[p]];
            for (int j = 0; j < r; j++) basis[k][j] = (uint8_t)((v[j] * iv) % p_mod);
            piv[k] = p;
            fp_f_vec_rec(n, r, p_mod, cols, i + 1, k + 1, basis, piv, f);
        }
    }
}

static int compute_fp_h(int n, int r, int p_mod, const uint8_t cols[][MAX_R], long long h[]) {
    long long f[MAX_R + 1] = {0};
    uint8_t basis[MAX_R][MAX_R];
    int piv[MAX_R];
    fp_f_vec_rec(n, r, p_mod, cols, 0, 0, basis, piv, f);
    if (f[r] == 0) return 0;
    f_to_h(r, f, h);
    if (h[1] != n - r || h[r] <= 0) return 0;
    return 1;
}

/* ==================== Exact Non-Representable Tightening Engine ==================== */
/* Given a linear matroid (r, n) with n <= 13, build its full basis bitmask table (size <= 1<<13 = 8192),
 * and iteratively TIGHTEN bases into circuit-hyperplanes (creating genuine non-representable matroids!)
 * while strictly reducing h_r -> h_r - 1 without changing h_0..h_{r-1}!!
 */
static int tighten_binary_matroid(int n, int r, const uint16_t *cols, long long h_out[]) {
    if (n > 13) return 0;
    static uint8_t is_basis[1 << 13];
    int Nmask = 1 << n;
    memset(is_basis, 0, Nmask);

    long long f[MAX_R + 1] = {0};
    /* Compute all independent sets & mark bases */
    for (int mask = 0; mask < Nmask; mask++) {
        int k = __builtin_popcount(mask);
        if (k > r) continue;
        /* Check linear independence over F_2 */
        uint16_t basis[MAX_R];
        int piv[MAX_R];
        int rk = 0, ok = 1;
        int m = mask;
        while (m) {
            int i = __builtin_ctz(m); m &= m - 1;
            uint16_t v = cols[i];
            for (int b = 0; b < rk; b++) if ((v >> piv[b]) & 1) v ^= basis[b];
            if (!v) { ok = 0; break; }
            piv[rk] = __builtin_ctz(v);
            basis[rk++] = v;
        }
        if (ok) {
            f[k]++;
            if (k == r) is_basis[mask] = 1;
        }
    }
    if (f[r] == 0) return 0;
    f_to_h(r, f, h_out);
    if (h_out[1] != n - r || h_out[r] <= 0) return 0;

    /* Greedily tighten as many bases into circuit-hyperplanes as possible! */
    int tightened = 0;
    for (int mask = 0; mask < Nmask; mask++) {
        if (!is_basis[mask]) continue;
        /* Check if EVERY (mask \ {x}) U {y} is in is_basis */
        int can_tighten = 1;
        int in_m = mask;
        int out_m = ((1 << n) - 1) ^ mask;
        while (in_m && can_tighten) {
            int x = __builtin_ctz(in_m); in_m &= in_m - 1;
            int base_minus_x = mask ^ (1 << x);
            int om = out_m;
            while (om) {
                int y = __builtin_ctz(om); om &= om - 1;
                if (!is_basis[base_minus_x | (1 << y)]) { can_tighten = 0; break; }
            }
        }
        if (can_tighten) {
            is_basis[mask] = 0;
            f[r]--;
            h_out[r]--;
            tightened++;
        }
    }
    return tightened;
}

/* ==================== Deduplicated Danger-Zone Collector ==================== */
#define MAX_REC 4096
typedef struct {
    int r;
    long long h[MAX_R + 1];
    double score;
    char tag[32];
} HRec;

static HRec recs[MAX_REC];
static int n_recs = 0;

/* Danger score: how "hard" is h to be a pure O-sequence?
 * Recall our Z3 scan found non-pure LC-flawless rank-6 O-seqs when h_r is small
 * compared to h_{r-1} and h_{r-2} (and when h_{r-1} / h_r approaches min(r, h_1))!
 */
static double danger_score(int r, const long long h[]) {
    if (h[r] <= 0) return -1.0;
    double s1 = (double)h[r - 1] / (double)h[r];
    double s2 = (double)h[r - 2] / (double)h[r];
    double peak = 0;
    for (int i = 1; i < r; i++) if (h[i] > peak) peak = (double)h[i];
    double s3 = peak / (double)h[r];
    return 3.0 * s1 + 1.5 * s2 + s3;
}

static void record_h(int r, const long long h[], const char *tag) {
    /* Only keep h-vectors where h[1] <= 6 (so Z3 can verify EXACTLY!) and h[r] small or score high! */
    if (h[1] < 3 || h[1] > 6) return;
    /* Check trivial impossible bound immediately! */
    int max_deg_r_divs = (r < h[1]) ? r : (int)h[1];
    if (h[r - 1] > (long long)max_deg_r_divs * h[r]) {
        printf("\n!!! INSTANT STANLEY PURE O-SEQUENCE COUNTEREXAMPLE (h_{r-1} > min(r,v)*h_r) !!!\n");
        printf("tag=%s h=(", tag);
        for (int i = 0; i <= r; i++) printf("%lld%s", h[i], i < r ? "," : ")\n");
        fflush(stdout);
    }
    double sc = danger_score(r, h);
    if (sc < 4.5 && h[r] > 12) return;
    /* Dedup */
    for (int i = 0; i < n_recs; i++) {
        if (recs[i].r == r && memcmp(recs[i].h, h, sizeof(long long) * (r + 1)) == 0) return;
    }
    if (n_recs < MAX_REC) {
        recs[n_recs].r = r;
        memcpy(recs[n_recs].h, h, sizeof(long long) * (r + 1));
        recs[n_recs].score = sc;
        strncpy(recs[n_recs].tag, tag, 31);
        recs[n_recs].tag[31] = 0;
        n_recs++;
    } else {
        /* Replace worst if better */
        int worst = 0;
        for (int i = 1; i < n_recs; i++) if (recs[i].score < recs[worst].score) worst = i;
        if (sc > recs[worst].score) {
            recs[worst].r = r;
            memcpy(recs[worst].h, h, sizeof(long long) * (r + 1));
            recs[worst].score = sc;
            strncpy(recs[worst].tag, tag, 31);
            recs[worst].tag[31] = 0;
        }
    }
}

static int cmp_hrec(const void *a, const void *b) {
    double sa = ((const HRec *)a)->score, sb = ((const HRec *)b)->score;
    return (sb > sa) - (sb < sa);
}

int main(void) {
    init_comb();
    rng_st = (uint64_t)time(NULL) ^ 0x42424242abcdefULL;

    /* Positive control: Fano matroid F_7 (r=3, n=7) -> h=(1,4,10,13) */
    uint16_t fano[7] = {1, 2, 4, 3, 5, 6, 7};
    long long hf[MAX_R + 1];
    compute_binary_h(7, 3, fano, hf);
    printf("Positive control Fano F_7: h=(%lld,%lld,%lld,%lld)\n", hf[0], hf[1], hf[2], hf[3]);
    if (hf[0]!=1 || hf[1]!=4 || hf[2]!=10 || hf[3]!=13) { fprintf(stderr, "FAIL Fano\n"); exit(1); }

    /* Positive control: Tightening on uniform-like matroid U_{3,6} over F_5 -> Vamos-like tightening */
    /* Wait: binary U_{2,3} has 3 bases {0,1},{0,2},{1,2}; tightening 1 basis leaves rank 2 with parallel pair! */
    uint16_t c3[3] = {1, 2, 3};
    long long ht[MAX_R + 1];
    int n_t = tighten_binary_matroid(3, 2, c3, ht);
    printf("Positive control tighten U_{2,3}: tightened=%d, h=(%lld,%lld,%lld)\n", n_t, ht[0], ht[1], ht[2]);

    /* 1. Evolutionary + Random Search over BINARY rank-6 and rank-7 matroids (n = 10, 11, 12) */
    printf("\nSearching Binary, Graphic, Ternary, F_5, and Tightened Non-Representable Matroids (rank 6 & 7)...\n");
    int configs[][2] = {
        {6, 10}, {6, 11}, {6, 12},
        {7, 11}, {7, 12}, {7, 13}
    };
    int n_cfg = 6;
    long long total_checked = 0, total_tightened = 0;

    for (int ci = 0; ci < n_cfg; ci++) {
        int r = configs[ci][0], n = configs[ci][1];
        /* Evolutionary Hill-Climbing over Binary Matroids (with I_r + (n-r) cols) */
        for (int run = 0; run < 200; run++) {
            uint16_t cols[MAX_N];
            for (int i = 0; i < r; i++) cols[i] = (uint16_t)(1 << i);
            for (int i = r; i < n; i++) cols[i] = (uint16_t)(1 + (xrng() % ((1 << r) - 1)));
            long long h[MAX_R + 1];
            double cur_sc = -1;
            if (compute_binary_h(n, r, cols, h)) {
                cur_sc = danger_score(r, h);
                record_h(r, h, "bin");
            }
            for (int step = 0; step < 80; step++) {
                int cidx = r + (int)(xrng() % (n - r));
                uint16_t old = cols[cidx];
                cols[cidx] ^= (uint16_t)(1 << (xrng() % r));
                if (cols[cidx] == 0) cols[cidx] = old;
                if (compute_binary_h(n, r, cols, h)) {
                    total_checked++;
                    double sc = danger_score(r, h);
                    record_h(r, h, "bin");
                    if (sc >= cur_sc || (xrng() % 10 == 0)) cur_sc = sc;
                    else cols[cidx] = old;
                } else {
                    cols[cidx] = old;
                }
            }
            /* Apply reverse circuit-hyperplane tightening to the extremal binary matroid! */
            if (n <= 12) {
                long long h2[MAX_R + 1];
                int t = tighten_binary_matroid(n, r, cols, h2);
                if (t > 0) {
                    total_tightened += t;
                    record_h(r, h2, "tight_bin");
                }
            }
        }

        /* Graphic matroids (rank r = |V| - 1 => |V| = r + 1 vertices, n edges, 2-connected!) */
        int nv = r + 1;
        for (int run = 0; run < 200; run++) {
            /* Start with spanning tree + (n - r) random edges */
            uint16_t cols[MAX_N];
            int eu[MAX_N], ev[MAX_N];
            for (int i = 0; i < r; i++) {
                eu[i] = i + 1;
                ev[i] = (int)(xrng() % (i + 1));
            }
            for (int i = r; i < n; i++) {
                int a = (int)(xrng() % nv), b = (int)(xrng() % nv);
                while (a == b) b = (int)(xrng() % nv);
                eu[i] = a; ev[i] = b;
            }
            /* Convert edges to incidence vectors over F_2 (drop vertex 0 -> r bits!) */
            for (int i = 0; i < n; i++) {
                uint16_t m = 0;
                if (eu[i] > 0) m |= (uint16_t)(1 << (eu[i] - 1));
                if (ev[i] > 0) m |= (uint16_t)(1 << (ev[i] - 1));
                cols[i] = m;
            }
            long long h[MAX_R + 1];
            double cur_sc = -1;
            if (compute_binary_h(n, r, cols, h)) { cur_sc = danger_score(r, h); record_h(r, h, "graph"); }
            for (int step = 0; step < 60; step++) {
                int ei = (int)(xrng() % n);
                uint16_t old = cols[ei];
                int a = (int)(xrng() % nv), b = (int)(xrng() % nv);
                while (a == b) b = (int)(xrng() % nv);
                uint16_t nm = 0;
                if (a > 0) nm |= (uint16_t)(1 << (a - 1));
                if (b > 0) nm |= (uint16_t)(1 << (b - 1));
                cols[ei] = nm;
                if (compute_binary_h(n, r, cols, h)) {
                    total_checked++;
                    double sc = danger_score(r, h);
                    record_h(r, h, "graph");
                    if (sc >= cur_sc || (xrng() % 10 == 0)) cur_sc = sc;
                    else cols[ei] = old;
                } else {
                    cols[ei] = old;
                }
            }
        }

        /* Ternary (F_3) and F_5 matroids (hill-climbing!) */
        for (int p_idx = 0; p_idx < 2; p_idx++) {
            int pm = (p_idx == 0) ? 3 : 5;
            const char *tag = (pm == 3) ? "F3" : "F5";
            for (int run = 0; run < 120; run++) {
                uint8_t cols[MAX_N][MAX_R];
                memset(cols, 0, sizeof(cols));
                for (int i = 0; i < r; i++) cols[i][i] = 1;
                for (int i = r; i < n; i++) {
                    for (int j = 0; j < r; j++) cols[i][j] = (uint8_t)(xrng() % pm);
                }
                long long h[MAX_R + 1];
                double cur_sc = -1;
                if (compute_fp_h(n, r, pm, cols, h)) { cur_sc = danger_score(r, h); record_h(r, h, tag); }
                for (int step = 0; step < 50; step++) {
                    int ci2 = r + (int)(xrng() % (n - r));
                    int ri2 = (int)(xrng() % r);
                    uint8_t old = cols[ci2][ri2];
                    cols[ci2][ri2] = (uint8_t)(xrng() % pm);
                    if (compute_fp_h(n, r, pm, cols, h)) {
                        total_checked++;
                        double sc = danger_score(r, h);
                        record_h(r, h, tag);
                        if (sc >= cur_sc || (xrng() % 10 == 0)) cur_sc = sc;
                        else cols[ci2][ri2] = old;
                    } else {
                        cols[ci2][ri2] = old;
                    }
                }
            }
        }
    }

    qsort(recs, n_recs, sizeof(HRec), cmp_hrec);
    printf("Total valid matroids evaluated: %lld, total circuit-hyperplanes tightened: %lld\n",
           total_checked, total_tightened);
    printf("Recorded %d distinct extremal h-vectors. Top 20 most dangerous:\n", n_recs);
    FILE *fp = fopen(".scratch/alg_comb_exp/matroid_hvecs.txt", "w");
    for (int i = 0; i < n_recs; i++) {
        if (i < 20) {
            printf("  [%2d] %-10s score=%6.2f  h=(", i, recs[i].tag, recs[i].score);
            for (int j = 0; j <= recs[i].r; j++) printf("%lld%s", recs[i].h[j], j < recs[i].r ? "," : ")\n");
        }
        if (fp) {
            fprintf(fp, "%s ", recs[i].tag);
            for (int j = 0; j <= recs[i].r; j++) fprintf(fp, "%lld%s", recs[i].h[j], j < recs[i].r ? "," : "\n");
        }
    }
    if (fp) fclose(fp);
    return 0;
}
