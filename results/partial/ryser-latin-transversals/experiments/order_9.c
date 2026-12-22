#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static uint64_t count_tr(const uint8_t L[9][9], int r, int cm, int sm) {
    if (r == 9) return 1;
    uint64_t t = 0;
    int av = 0x1ff ^ cm;
    while (av) {
        int c = __builtin_ctz(av); av &= av - 1;
        int s = L[r][c];
        if (sm & (1 << s)) continue;
        t += count_tr(L, r + 1, cm | (1 << c), sm | (1 << s));
    }
    return t;
}

static int verify9(const uint8_t L[9][9]) {
    for (int r = 0; r < 9; r++) {
        int m = 0; for (int c = 0; c < 9; c++) m |= (1 << L[r][c]);
        if (m != 0x1ff) return 0;
    }
    for (int c = 0; c < 9; c++) {
        int m = 0; for (int r = 0; r < 9; r++) m |= (1 << L[r][c]);
        if (m != 0x1ff) return 0;
    }
    return 1;
}

static const uint8_t Z5[5][5] = {
    {0,1,2,3,4},
    {4,0,1,2,3},
    {3,4,0,1,2},
    {2,3,4,0,1},
    {1,2,3,4,0}
};
static const uint8_t N5[5][5] = {
    {0,1,2,3,4},
    {1,0,3,4,2},
    {2,4,0,1,3},
    {3,2,4,0,1},
    {4,3,1,2,0}
};
static void gen_perms(int p[120][5]) {
    int a[5] = {0,1,2,3,4};
    int k = 0;
    do {
        for (int i = 0; i < 5; i++) p[k][i] = a[i];
        k++;
        int i = 3; while (i >= 0 && a[i] >= a[i+1]) i--;
        if (i < 0) break;
        int j = 4; while (a[j] <= a[i]) j--;
        int t = a[i]; a[i] = a[j]; a[j] = t;
        for (int l = i+1, r = 4; l < r; l++, r--) { t = a[l]; a[l] = a[r]; a[r] = t; }
    } while (1);
}

int main(void) {
    int n5_tr = 0;
    int perms[120][5];
    gen_perms(perms);
    for (int p = 0; p < 120; p++) {
        int sm = 0;
        for (int r = 0; r < 5; r++) sm |= (1 << N5[r][perms[p][r]]);
        if (sm == 31) n5_tr++;
    }
    printf("N5 transversals = %d\n", n5_tr);

    uint64_t best = 999999999ULL;
    uint8_t bestL[9][9];
    uint64_t rng = 123456789ULL;
    #define RNEXT() (rng ^= rng << 13, rng ^= rng >> 7, rng ^= rng << 17, rng)

    uint8_t base_col4[2][5][5];
    for (int t = 0; t < 2; t++) {
        const uint8_t (*src)[5] = (t == 0) ? Z5 : N5;
        for (int s = 0; s < 5; s++) {
            int rr = 0;
            for (int r = 0; r < 5; r++) if (src[r][0] == s) rr = r;
            for (int c = 0; c < 4; c++) base_col4[t][s][c] = src[rr][c + 1];
            base_col4[t][s][4] = (uint8_t)s;
        }
    }

    for (int tAA = 0; tAA < 2; tAA++) {
      for (int tAB = 0; tAB < 2; tAB++) {
        for (int tBA = 0; tBA < 2; tBA++) {
          uint64_t local_best = 999999999ULL;
          for (int trial = 0; trial < 2000; trial++) {
              int *pAA_s = perms[RNEXT() % 120];
              int *pAB = perms[RNEXT() % 120];
              int *pBA = perms[RNEXT() % 120];
              int cAB[4] = {0,1,2,3}, rBA[4] = {0,1,2,3}, sB[4] = {0,1,2,3};
              for (int i = 3; i > 0; i--) { int j = RNEXT() % (i+1); int t = cAB[i]; cAB[i] = cAB[j]; cAB[j] = t; }
              for (int i = 3; i > 0; i--) { int j = RNEXT() % (i+1); int t = rBA[i]; rBA[i] = rBA[j]; rBA[j] = t; }
              for (int i = 3; i > 0; i--) { int j = RNEXT() % (i+1); int t = sB[i]; sB[i] = sB[j]; sB[j] = t; }

              int ipAB[5], ipBA[5];
              for (int i = 0; i < 5; i++) { ipAB[pAB[i]] = i; ipBA[pBA[i]] = i; }

              int *q = perms[RNEXT() % 120];
              int iq[5]; for (int i = 0; i < 5; i++) iq[q[i]] = i;
              uint8_t L[9][9];
              const uint8_t (*AA)[5] = (tAA == 0) ? Z5 : N5;
              int ipAA[5]; for (int i = 0; i < 5; i++) ipAA[pAA_s[i]] = i;
              for (int r = 0; r < 5; r++) {
                  for (int c = 0; c < 5; c++) {
                      int v = AA[pAA_s[r]][pAA_s[iq[c]]];
                      if (v == 0) L[r][c] = (uint8_t)r;
                      else L[r][c] = (uint8_t)(5 + sB[v - 1]);
                  }
              }
              for (int r = 0; r < 5; r++)
                  for (int j = 0; j < 4; j++)
                      L[r][5 + j] = (uint8_t)ipAB[base_col4[tAB][pAB[r]][cAB[j]]];
              for (int c = 0; c < 5; c++)
                  for (int i = 0; i < 4; i++)
                      L[5 + i][c] = (uint8_t)ipBA[base_col4[tBA][pBA[iq[c]]][rBA[i]]];
              for (int i = 0; i < 4; i++)
                  for (int j = 0; j < 4; j++)
                      L[5 + i][5 + j] = (uint8_t)(5 + ((i + j) % 4));

              if (!verify9(L)) { printf("BUG!\n"); return 1; }
              uint64_t tr = count_tr(L, 0, 0, 0);
              if (tr < local_best) local_best = tr;
              if (tr < best) { best = tr; memcpy(bestL, L, sizeof(L)); }
          }
          printf("(%s, %s, %s, Z4): min transversals = %llu\n",
                 tAA ? "N5" : "Z5", tAB ? "N5" : "Z5", tBA ? "N5" : "Z5",
                 (unsigned long long)local_best);
        }
      }
    }
    printf("OVERALL BEST = %llu\n", (unsigned long long)best);
    return 0;
}
