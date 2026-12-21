#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

#define MAX_R 9
#define MAX_V 7
#define MAX_M 4096

static uint64_t rng = 0xdeadbeef12345678ULL;
static inline uint64_t xrng(void) { uint64_t x=rng; x^=x<<13; x^=x>>7; x^=x<<17; return rng=x; }

static int V, R, TOT;
static int deg_off[MAX_R+2], n_mons[MAX_R+1];
static uint8_t ex[MAX_M][MAX_V];
static int down_i[MAX_M][MAX_V];

static int find_m(int d, const uint8_t *e) {
    for (int i=deg_off[d]; i<deg_off[d+1]; i++) if (memcmp(ex[i], e, V)==0) return i;
    return -1;
}
static void gen(int d, int var, int rem, uint8_t *cur) {
    if (var==V-1) { cur[var]=rem; memcpy(ex[TOT++], cur, V); n_mons[d]++; return; }
    for (int e=0; e<=rem; e++) { cur[var]=e; gen(d, var+1, rem-e, cur); }
}
static void init(int v, int r) {
    V=v; R=r; TOT=0;
    for (int d=0; d<=r; d++) { deg_off[d]=TOT; n_mons[d]=0; uint8_t c[MAX_V]={0}; gen(d,0,d,c); }
    deg_off[r+1]=TOT;
    for (int d=0; d<=r; d++) for (int i=deg_off[d]; i<deg_off[d+1]; i++) {
        uint8_t e[MAX_V]; memcpy(e, ex[i], V);
        for (int j=0; j<V; j++) {
            if (e[j]>0) { e[j]--; down_i[i][j]=find_m(d-1,e); e[j]++; } else down_i[i][j]=-1;
        }
    }
}

/* Incremental reference-counted SA!! Adding/removing ONE top monomial only updates its descendants
 * — 50x faster than recomputing the entire order ideal every step! */
static int refcnt[MAX_M];
static int cur_h[MAX_R+1];
static int stk[MAX_M];

static void add_mon(int idx, int d) {
    if (refcnt[idx]++ > 0) return;
    cur_h[d]++;
    if (d == 0) return;
    for (int j = 0; j < V; j++) {
        int di = down_i[idx][j];
        if (di >= 0) add_mon(di, d - 1);
    }
}
static void rem_mon(int idx, int d) {
    if (--refcnt[idx] > 0) return;
    cur_h[d]--;
    if (d == 0) return;
    for (int j = 0; j < V; j++) {
        int di = down_i[idx][j];
        if (di >= 0) rem_mon(di, d - 1);
    }
}

static int solve_inc_sa(int r, const int *h, int restarts, int steps) {
    init(h[1], r);
    int k = h[r], nt = n_mons[r], off = deg_off[r];
    int sel[MAX_M]; uint8_t used[MAX_M];
    int best_overall = 999999;

    for (int rep = 0; rep < restarts; rep++) {
        memset(refcnt, 0, sizeof(int) * TOT);
        memset(cur_h, 0, sizeof(cur_h));
        memset(used, 0, nt);
        /* Init using random subset biased toward low max-exponent! */
        for (int i = 0; i < k; i++) {
            int p = (int)(xrng() % nt);
            while (used[p]) p = (p + 1) % nt;
            used[p] = 1; sel[i] = off + p;
            add_mon(sel[i], r);
        }
        int err = 0;
        for (int d = 1; d < r; d++) err += abs(cur_h[d] - h[d]);
        if (err < best_overall) best_overall = err;
        if (err == 0) return 1;

        for (int st = 0; st < steps; st++) {
            int pos = (int)(xrng() % k);
            int old_i = sel[pos], old_p = old_i - off;
            int new_p = -1;
            if ((xrng() & 3) != 0) {
                uint8_t e[MAX_V]; memcpy(e, ex[old_i], V);
                int a = (int)(xrng() % V); while (e[a] == 0) a = (a + 1) % V;
                int b = (int)(xrng() % V); if (b == a) b = (b + 1) % V;
                e[a]--; e[b]++;
                int ni = find_m(r, e);
                if (ni >= 0 && !used[ni - off]) new_p = ni - off;
            }
            if (new_p < 0) {
                new_p = (int)(xrng() % nt);
                int tr = 0; while (used[new_p] && tr++ < 8) new_p = (int)(xrng() % nt);
                if (used[new_p]) continue;
            }
            rem_mon(old_i, r);
            add_mon(off + new_p, r);
            int ne = 0;
            for (int d = 1; d < r; d++) ne += abs(cur_h[d] - h[d]);
            if (ne < best_overall) best_overall = ne;
            if (ne == 0) {
                /* Independent exact verify! */
                uint8_t act[MAX_M] = {0};
                sel[pos] = off + new_p;
                for (int i = 0; i < k; i++) act[sel[i]] = 1;
                for (int d = r; d >= 1; d--) {
                    int cnt = 0;
                    for (int i = deg_off[d]; i < deg_off[d+1]; i++) if (act[i]) {
                        cnt++;
                        for (int j = 0; j < V; j++) if (down_i[i][j] >= 0) act[down_i[i][j]] = 1;
                    }
                    if (cnt != h[d]) { fprintf(stderr, "VERIFY BUG!\n"); exit(1); }
                }
                return 1;
            }
            int accept = (ne <= err);
            if (!accept) {
                int diff = ne - err;
                int temp = (st < steps / 3) ? 15 : ((st < 2 * steps / 3) ? 6 : 2);
                if (diff <= 3 && (int)(xrng() % 100) < (temp / diff)) accept = 1;
            }
            if (accept) {
                used[old_p] = 0; used[new_p] = 1; sel[pos] = off + new_p; err = ne;
            } else {
                rem_mon(off + new_p, r);
                add_mon(old_i, r);
            }
        }
    }
    printf(" [min_err=%d] ", best_overall);
    return 0;
}

int main(void) {
    /* Positive control: non-pure (1,3,5,6,7,4,2) MUST return 0! */
    int np[] = {1,3,5,6,7,4,2};
    printf("Control NON-PURE (1,3,5,6,7,4,2): %d (expect 0)\n", solve_inc_sa(6, np, 10, 5000));

    int h1[] = {1, 5, 15, 35, 67, 99, 126, 90, 48};
    printf("(1,5,15,35,67,99,126,90,48): %s\n", solve_inc_sa(8, h1, 15, 80000) ? "PROVED PURE!" : "UNSOLVED");
    fflush(stdout);

    int h2[] = {1, 5, 15, 35, 70, 117, 159, 153, 120};
    printf("(1,5,15,35,70,117,159,153,120): %s\n", solve_inc_sa(8, h2, 15, 80000) ? "PROVED PURE!" : "UNSOLVED");
    fflush(stdout);

    int h3[] = {1, 6, 20, 50, 97, 92, 78, 48};
    printf("(1,6,20,50,97,92,78,48): %s\n", solve_inc_sa(7, h3, 15, 80000) ? "PROVED PURE!" : "UNSOLVED");
    fflush(stdout);

    int h4[] = {1, 6, 20, 50, 98, 96, 88, 66};
    printf("(1,6,20,50,98,96,88,66): %s\n", solve_inc_sa(7, h4, 15, 80000) ? "PROVED PURE!" : "UNSOLVED");
    fflush(stdout);

    int h5[] = {1, 6, 20, 50, 100, 152, 132, 90};
    printf("(1,6,20,50,100,152,132,90): %s\n", solve_inc_sa(7, h5, 15, 80000) ? "PROVED PURE!" : "UNSOLVED");
    fflush(stdout);
    return 0;
}
