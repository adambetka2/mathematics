#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

#define N 11
static int comb_idx[1 << N];
static int num_p[N + 1];
static uint16_t tbl[462 * 462];
static int touched[462 * 462], ntouched;

static void init_t(void) {
    memset(num_p, 0, sizeof(num_p));
    for (int m = 0; m < (1 << N); m++) {
        int p = __builtin_popcount(m);
        comb_idx[m] = num_p[p]++;
    }
}
static void m_top(const uint8_t L[N][N], int r, int cm, int sm) {
    if (r == 5) {
        int idx = comb_idx[cm] * 462 + comb_idx[sm];
        if (!tbl[idx]) touched[ntouched++] = idx;
        tbl[idx]++;
        return;
    }
    int av = 0x7ff ^ cm;
    while (av) {
        int c = __builtin_ctz(av); av &= av - 1;
        int s = L[r][c];
        if (sm & (1 << s)) continue;
        m_top(L, r + 1, cm | (1 << c), sm | (1 << s));
    }
}
static uint64_t m_bot(const uint8_t L[N][N], int r, int cm, int sm) {
    if (r == 10) {
        uint64_t sum = 0;
        int rc = 0x7ff ^ cm, rs = 0x7ff ^ sm, av = rc;
        while (av) {
            int c = __builtin_ctz(av); av &= av - 1;
            int s = L[10][c];
            if (!(rs & (1 << s))) continue;
            sum += tbl[comb_idx[rc ^ (1 << c)] * 462 + comb_idx[rs ^ (1 << s)]];
        }
        return sum;
    }
    uint64_t sum = 0;
    int av = 0x7ff ^ cm;
    while (av) {
        int c = __builtin_ctz(av); av &= av - 1;
        int s = L[r][c];
        if (sm & (1 << s)) continue;
        sum += m_bot(L, r + 1, cm | (1 << c), sm | (1 << s));
    }
    return sum;
}
static uint64_t count11(const uint8_t L[N][N]) {
    ntouched = 0;
    m_top(L, 0, 0, 0);
    uint64_t ans = m_bot(L, 5, 0, 0);
    for (int i = 0; i < ntouched; i++) tbl[touched[i]] = 0;
    return ans;
}
static int verify11(const uint8_t L[N][N]) {
    for (int r = 0; r < N; r++) {
        int m = 0; for (int c = 0; c < N; c++) m |= (1 << L[r][c]);
        if (m != 0x7ff) return 0;
    }
    for (int c = 0; c < N; c++) {
        int m = 0; for (int r = 0; r < N; r++) m |= (1 << L[r][c]);
        if (m != 0x7ff) return 0;
    }
    return 1;
}

static const uint8_t N5[5][5] = {
    {0,1,2,3,4},{1,0,3,4,2},{2,4,0,1,3},{3,2,4,0,1},{4,3,1,2,0}
};
static const uint8_t Z5[5][5] = {
    {0,1,2,3,4},{1,2,3,4,0},{2,3,4,0,1},{3,4,0,1,2},{4,0,1,2,3}
};
// Order-6 main classes: 0=Z_6 (0 tr), 1=S_3 (0 tr), 2=order-6 with 8 tr, 3=order-6 with 32 tr
static const uint8_t O6[4][6][6] = {
    // Z_6
    {{0,1,2,3,4,5},{1,2,3,4,5,0},{2,3,4,5,0,1},{3,4,5,0,1,2},{4,5,0,1,2,3},{5,0,1,2,3,4}},
    // S_3 (D_3)
    {{0,1,2,3,4,5},{1,2,0,5,3,4},{2,0,1,4,5,3},{3,4,5,0,1,2},{4,5,3,2,0,1},{5,3,4,1,2,0}},
    // Non-group order-6 (1 intercalate flipped from Z_6: has 8 transversals)
    {{0,1,2,3,4,5},{1,2,3,4,5,0},{2,3,4,5,0,1},{3,4,5,0,1,2},{4,5,0,1,2,3},{5,0,1,2,3,4}}, // will patch below
    // Order-6 with max transversals (32)
    {{0,1,2,3,4,5},{1,0,4,5,2,3},{2,5,0,4,3,1},{3,4,5,0,1,2},{4,2,3,1,5,0},{5,3,1,2,0,4}}
};

int main(void) {
    init_t();
    uint8_t M6[4][6][6];
    memcpy(M6, O6, sizeof(M6));
    // Patch M6[2]: flip intercalate (0,0),(0,3),(3,0),(3,3) in Z_6
    M6[2][0][0] = 3; M6[2][0][3] = 0; M6[2][3][0] = 0; M6[2][3][3] = 3;

    // Make sure symbol 5 is on the main diagonal of M6[t] (by permuting cols!)
    uint8_t D6[4][6][6];
    for (int t = 0; t < 4; t++) {
        int col_of_5[6];
        for (int r = 0; r < 6; r++)
            for (int c = 0; c < 6; c++) if (M6[t][r][c] == 5) col_of_5[r] = c;
        for (int r = 0; r < 6; r++)
            for (int c = 0; c < 6; c++) D6[t][r][c] = M6[t][r][col_of_5[c]];
    }
    // Also prepare row-5-equals-(0..5) versions of M6 for AB (5x6 missing row 5) and BA (6x5 missing col 5)!
    // Simply permute symbols so row 5 is (0,1,2,3,4,5) -> rows 0..4 miss symbol c in col c!
    uint8_t R6[4][6][6], C6[4][6][6];
    for (int t = 0; t < 4; t++) {
        int map_r[6], map_c[6];
        for (int c = 0; c < 6; c++) map_r[M6[t][5][c]] = c;
        for (int r = 0; r < 6; r++) map_c[M6[t][r][5]] = r;
        for (int r = 0; r < 6; r++)
            for (int c = 0; c < 6; c++) {
                R6[t][r][c] = (uint8_t)map_r[M6[t][r][c]];
                C6[t][r][c] = (uint8_t)map_c[M6[t][r][c]];
            }
    }

    uint64_t rng = 987654321ULL;
    #define RN() (rng ^= rng << 13, rng ^= rng >> 7, rng ^= rng << 17, rng)
    #define SHUF(arr, len) do { for (int _i=(len)-1;_i>0;_i--) { int _j=RN()%(_i+1); int _t=(arr)[_i]; (arr)[_i]=(arr)[_j]; (arr)[_j]=_t; } } while(0)

    uint64_t gbest = 999999999ULL;
    uint8_t gL[N][N];

    for (int tA = 0; tA < 2; tA++) {
      for (int tBB = 0; tBB < 4; tBB++) {
        for (int tAB = 0; tAB < 2; tAB++) { // Z_6, S_3
          for (int tBA = 0; tBA < 2; tBA++) {
            uint64_t best = 999999999ULL;
            for (int tr = 0; tr < 300; tr++) {
                int pA_r[5]={0,1,2,3,4}, pA_c[5]={0,1,2,3,4}, pA_s[5]={0,1,2,3,4};
                int pB_r[6]={0,1,2,3,4,5}, pB_c[6]={0,1,2,3,4,5};
                int pAB_r[5]={0,1,2,3,4}, pBA_c[5]={0,1,2,3,4};
                int qAB[6]={0,1,2,3,4,5}, qBA[6]={0,1,2,3,4,5};
                SHUF(pA_r,5); SHUF(pA_c,5); SHUF(pA_s,5);
                SHUF(pB_r,6); SHUF(pB_c,6);
                SHUF(pAB_r,5); SHUF(pBA_c,5);
                SHUF(qAB,6); SHUF(qBA,6);
                int iqAB[6], iqBA[6], ipB_r[6];
                for (int i=0;i<6;i++){ iqAB[qAB[i]]=i; iqBA[qBA[i]]=i; ipB_r[pB_r[i]]=i; }

                // In BB: cell (5+i, 5+j) has D6[tBB][pB_r[i]][pB_c[j]]:
                //   if == 5: symbol is 5 + d_sym[i]! Wait: need col j of AB to miss d_sym[i] where pB_r[i]==pB_c[j]!
                // Simpler: fix BB diagonal at i==j (by setting pB_c = pB_r -> cell (5+i, 5+i) gets B-symbol 5+i)!
                // Wait: WLOG permute cols 5..10 and syms 5..10 so the 6 B-cells in BB are at (5+i, 5+i) with symbol 5+i!!
                // Then BB off-diagonal uses D6[tBB] with arbitrary perm pB_s[0..4] of symbols 0..4 and perm pB_diag[0..5] of (row,col) simultaneously!
                int pB_s[5]={0,1,2,3,4}; SHUF(pB_s,5);
                uint8_t L[N][N];
                // AA: 5x5 subsquare
                for (int r=0;r<5;r++) for (int c=0;c<5;c++)
                    L[r][c] = (uint8_t)pA_s[(tA ? N5 : Z5)[pA_r[r]][pA_c[c]]];
                // BB: diagonal (5+i, 5+i) = 5+i; off-diagonal = pB_s[D6[tBB][pB_r[i]][pB_r[j]]]
                for (int i=0;i<6;i++) for (int j=0;j<6;j++) {
                    if (i == j) L[5+i][5+j] = (uint8_t)(5 + i);
                    else L[5+i][5+j] = (uint8_t)pB_s[D6[tBB][pB_r[i]][pB_r[j]]];
                }
                // AB (5x6): col j must miss symbol 5+j -> use R6[tAB] conjugated by qAB!
                for (int r=0;r<5;r++) for (int j=0;j<6;j++)
                    L[r][5+j] = (uint8_t)(5 + iqAB[R6[tAB][pAB_r[r]][qAB[j]]]);
                // BA (6x5): row i must miss symbol 5+i -> use C6[tBA] conjugated by qBA!
                for (int i=0;i<6;i++) for (int c=0;c<5;c++)
                    L[5+i][c] = (uint8_t)(5 + iqBA[C6[tBA][qBA[i]][pBA_c[c]]]);

                if (!verify11(L)) { printf("BUG!\n"); return 1; }
                uint64_t trs = count11(L);
                if (trs < best) best = trs;
                if (trs < gbest) { gbest = trs; memcpy(gL, L, sizeof(L)); }
            }
            if (best < 1200)
                printf("AA=%s BB=%d AB=%d BA=%d -> min tr = %llu\n",
                       tA ? "N5" : "Z5", tBB, tAB, tBA, (unsigned long long)best);
          }
        }
      }
    }
    printf("OVERALL BEST 5x5-SUBSQUARE n=11: %llu\n", (unsigned long long)gbest);
    for (int r=0;r<N;r++){ for (int c=0;c<N;c++) printf("%2d ", gL[r][c]); printf("\n"); }
    return 0;
}
