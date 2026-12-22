#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <sys/stat.h>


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
    if (f[r] == 0) return 0;
    f_to_h(r, f, h);
    if (h[1] != n - r || h[r] <= 0) return 0;
    return 1;
}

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

static int tighten_binary_matroid(int n, int r, const uint16_t *cols, long long h_out[]) {
    if (n > 13) return 0;
    static uint8_t is_basis[1 << 13];
    int Nmask = 1 << n;
    memset(is_basis, 0, Nmask);

    long long f[MAX_R + 1] = {0};
    for (int mask = 0; mask < Nmask; mask++) {
        int k = __builtin_popcount(mask);
        if (k > r) continue;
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

    int tightened = 0;
    for (int mask = 0; mask < Nmask; mask++) {
        if (!is_basis[mask]) continue;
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

#define MAX_REC 4096
typedef struct {
    int r;
    long long h[MAX_R + 1];
    double score;
    char tag[32];
} HRec;

static HRec recs[MAX_REC];
static int n_recs = 0;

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
    if (h[1] < 3 || h[1] > 6) return;
    int max_deg_r_divs = (r < h[1]) ? r : (int)h[1];
    if (h[r - 1] > (long long)max_deg_r_divs * h[r]) {
        printf("\n!!! INSTANT STANLEY PURE O-SEQUENCE COUNTEREXAMPLE (h_{r-1} > min(r,v)*h_r) !!!\n");
        printf("tag=%s h=(", tag);
        for (int i = 0; i <= r; i++) printf("%lld%s", h[i], i < r ? "," : ")\n");
        fflush(stdout);
    }
    double sc = danger_score(r, h);
    if (sc < 4.5 && h[r] > 12) return;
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

    uint16_t fano[7] = {1, 2, 4, 3, 5, 6, 7};
    long long hf[MAX_R + 1];
    compute_binary_h(7, 3, fano, hf);
    printf("Positive control Fano F_7: h=(%lld,%lld,%lld,%lld)\n", hf[0], hf[1], hf[2], hf[3]);
    if (hf[0]!=1 || hf[1]!=4 || hf[2]!=10 || hf[3]!=13) { fprintf(stderr, "FAIL Fano\n"); exit(1); }

    uint16_t c3[3] = {1, 2, 3};
    long long ht[MAX_R + 1];
    int n_t = tighten_binary_matroid(3, 2, c3, ht);
    printf("Positive control tighten U_{2,3}: tightened=%d, h=(%lld,%lld,%lld)\n", n_t, ht[0], ht[1], ht[2]);

    printf("\nSearching Binary, Graphic, Ternary, F_5, and Tightened Non-Representable Matroids (rank 6 & 7)...\n");
    int configs[][2] = {
        {6, 10}, {6, 11}, {6, 12},
        {7, 11}, {7, 12}, {7, 13}
    };
    int n_cfg = 6;
    long long total_checked = 0, total_tightened = 0;

    for (int ci = 0; ci < n_cfg; ci++) {
        int r = configs[ci][0], n = configs[ci][1];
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
            if (n <= 12) {
                long long h2[MAX_R + 1];
                int t = tighten_binary_matroid(n, r, cols, h2);
                if (t > 0) {
                    total_tightened += t;
                    record_h(r, h2, "tight_bin");
                }
            }
        }

        int nv = r + 1;
        for (int run = 0; run < 200; run++) {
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
    mkdir(".scratch", 0755);
    FILE *fp = fopen(".scratch/matroid_hvecs.txt", "w");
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
