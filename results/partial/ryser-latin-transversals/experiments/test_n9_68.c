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

// Unique non-group 5x5 Latin square N5 (3 transversals!), with diagonal = 0..4?
// Let's write N5 with CONSTANT main diagonal = 4 (Wait: does N5 have a transversal? Yes, 3 of them!
// Pick a transversal -> permute cols so the transversal is on the main diagonal! Wait: we want
// the 5 cells of symbol 0 in N5 to be on the main diagonal, so off-diagonal has symbols 1,2,3,4!)
// Wait: in ANY 5x5 Latin square, symbol 0 appears once per row & col -> permute cols so symbol 0 is on main diagonal!
static const uint8_t Z5[5][5] = {
    {0,1,2,3,4},
    {4,0,1,2,3},
    {3,4,0,1,2},
    {2,3,4,0,1},
    {1,2,3,4,0}
};
// N5 with symbol 0 on main diagonal:
// Original N5:
// 0 1 2 3 4
// 1 0 3 4 2
// 2 4 0 1 3
// 3 2 4 0 1
// 4 3 1 2 0
// Swap rows 0 & 1? No, swap cols 0 & 1? Wait: sym 0 is at (0,0),(1,1),(2,2),(3,3),(4,4) ALREADY!!
// Wait: check if that N5 is really N5 (has 3 transversals, not 15)!
static const uint8_t N5[5][5] = {
    {0,1,2,3,4},
    {1,0,3,4,2},
    {2,4,0,1,3},
    {3,2,4,0,1},
    {4,3,1,2,0}
};
// Check permutations of 5 elements (120 of them)
static void gen_perms(int p[120][5]) {
    int a[5] = {0,1,2,3,4};
    int k = 0;
    do {
        for (int i = 0; i < 5; i++) p[k][i] = a[i];
        k++;
        // next_permutation
        int i = 3; while (i >= 0 && a[i] >= a[i+1]) i--;
        if (i < 0) break;
        int j = 4; while (a[j] <= a[i]) j--;
        int t = a[i]; a[i] = a[j]; a[j] = t;
        for (int l = i+1, r = 4; l < r; l++, r--) { t = a[l]; a[l] = a[r]; a[r] = t; }
    } while (1);
}

int main(void) {
    // Verify N5 has 3 transversals
    int n5_tr = 0;
    int perms[120][5];
    gen_perms(perms);
    for (int p = 0; p < 120; p++) {
        int sm = 0;
        for (int r = 0; r < 5; r++) sm |= (1 << N5[r][perms[p][r]]);
        if (sm == 31) n5_tr++;
    }
    printf("N5 transversals = %d\n", n5_tr);

    // Build ALL 9x9 squares with:
    //   B x B = Z_4 (syms 5..8)
    //   A x A off-diagonal: block AA in {Z5, N5} mapped {1..4}->{5..8}, diagonal (r, r) -> sym d[r] in {0..4}
    //   A x B (5x4): rows 0..4, cols 5..8 -> block AB (a 5x5 square in {Z5, N5} with its 5-th col = d[r] deleted!)
    //   B x A (4x5): rows 5..8, cols 0..4 -> block BA (a 5x5 square in {Z5, N5} with its 5-th row = d[c] deleted!)
    // Notice: fixing AA = N5 (or Z5), d[r] = r (diagonal), then AB is any 5x5 square whose col 4 is (0,1,2,3,4),
    // and BA is any 5x5 square whose row 4 is (0,1,2,3,4)!
    // Even more generally: permute symbols {5..8} in AA (24 ways), permute rows/cols of AB & BA keeping missing sym = r!
    // Let's test ALL combinations of {Z5, N5} for (AA, AB, BA) and ALL 24 symbol-perms of {5..8} in AA and {5..8} in BB,
    // plus ALL 120 perms of {0..4} in AB and BA!
    // Wait: AB's 4 cols are a 5x4 Latin rectangle missing symbol r in row r.
    // Given a 5x5 square M whose 0-positions are on the main diagonal (M[r][r]==0),
    // if we map symbol 0 -> nothing? No! We need row r of AB to be missing symbol d[r]!
    // Easy: take ANY 5x5 square M with a transversal of 5 DISTINCT symbols at (r, col0[r])?
    // Even simpler: in M (with 0 on diagonal), permute rows/cols so col 4 has M[r][4] = r (wait: col 4 is a permutation!).
    // Wait: if we fix col 4 of M to be (0,1,2,3,4), then cols 0..3 of M have row r missing symbol r!
    // And there are TWO isotopy classes of 5x5 squares (Z5, N5), and we can apply ANY permutation pi of {0..4} to
    // symbols AND rows simultaneously: M'[r][c] = pi^{-1}(M[pi(r)][c]) still has M'[r][4] = r!
    // Wait: for AB, row r must miss d[r]; for BA, col c must miss d[c]!
    // Let's sample ALL combos of (AA_type, AB_type, BA_type, BB_type in {Z4, V4}) + 5000 random isotopies of each block!
    uint64_t best = 999999999ULL;
    uint8_t bestL[9][9];
    uint64_t rng = 123456789ULL;
    #define RNEXT() (rng ^= rng << 13, rng ^= rng >> 7, rng ^= rng << 17, rng)

    // Precompute versions of Z5 and N5 with col 4 = (0,1,2,3,4)
    // In Z5: col 0 is (0,4,3,2,1). Just reorder rows as (0,4,3,2,1) -> col 0 is (0,1,2,3,4), move col 0 to col 4!
    uint8_t base_col4[2][5][5];
    for (int t = 0; t < 2; t++) {
        const uint8_t (*src)[5] = (t == 0) ? Z5 : N5;
        // Find for each sym s the row r where src[r][0] == s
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
              // random perm of 4 cols of AB, 4 rows of BA, 4 syms of B
              int cAB[4] = {0,1,2,3}, rBA[4] = {0,1,2,3}, sB[4] = {0,1,2,3};
              for (int i = 3; i > 0; i--) { int j = RNEXT() % (i+1); int t = cAB[i]; cAB[i] = cAB[j]; cAB[j] = t; }
              for (int i = 3; i > 0; i--) { int j = RNEXT() % (i+1); int t = rBA[i]; rBA[i] = rBA[j]; rBA[j] = t; }
              for (int i = 3; i > 0; i--) { int j = RNEXT() % (i+1); int t = sB[i]; sB[i] = sB[j]; sB[j] = t; }

              // Inverse of pAB, pBA
              int ipAB[5], ipBA[5];
              for (int i = 0; i < 5; i++) { ipAB[pAB[i]] = i; ipBA[pBA[i]] = i; }

              // Permute diagonal of AA? Use d[r] = r (by relabeling symbols 0..4 WLOG!)
              // Actually AA can have its 0-positions at ANY permutation q(r) of columns!
              int *q = perms[RNEXT() % 120]; // A-entry in row r is at col q[r], with symbol r!
              int iq[5]; for (int i = 0; i < 5; i++) iq[q[i]] = i;
              // Then in row r, missing A-sym is r (same as d[r]=r).
              // In col c, missing A-sym is iq[c]!
              uint8_t L[9][9];
              const uint8_t (*AA)[5] = (tAA == 0) ? Z5 : N5;
              // AA has 0 on main diagonal -> put row r, col c -> AA[r][iq[c]]!
              // Wait: when c == q[r], iq[c] == r, so AA[r][r] == 0 -> symbol r!
              // When c != q[r], AA[r][iq[c]] in {1..4} -> symbol 5 + sB[AA[r][iq[c]] - 1]!
              // Wait: can also conjugate AA by perm of {0..4} keeping 0 fixed? We can permute rows/cols of AA by pAA_s!
              int ipAA[5]; for (int i = 0; i < 5; i++) ipAA[pAA_s[i]] = i;
              for (int r = 0; r < 5; r++) {
                  for (int c = 0; c < 5; c++) {
                      int v = AA[pAA_s[r]][pAA_s[iq[c]]];
                      if (v == 0) L[r][c] = (uint8_t)r;
                      else L[r][c] = (uint8_t)(5 + sB[v - 1]);
                  }
              }
              // AB: row r must miss symbol r
              for (int r = 0; r < 5; r++)
                  for (int j = 0; j < 4; j++)
                      L[r][5 + j] = (uint8_t)ipAB[base_col4[tAB][pAB[r]][cAB[j]]];
              // BA: col c must miss symbol iq[c]
              for (int c = 0; c < 5; c++)
                  for (int i = 0; i < 4; i++)
                      L[5 + i][c] = (uint8_t)ipBA[base_col4[tBA][pBA[iq[c]]][rBA[i]]];
              // BB: Z_4 on 5..8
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
