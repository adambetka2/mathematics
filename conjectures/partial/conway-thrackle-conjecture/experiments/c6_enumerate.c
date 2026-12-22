#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>


static const int cross_pairs[9][2] = {
    {0,2}, {0,3}, {0,4},
    {1,3}, {1,4}, {1,5},
    {2,4}, {2,5},
    {3,5}
};
static const int edge_cids[6][3] = {
    {0, 1, 2},
    {3, 4, 5},
    {0, 6, 7},
    {1, 3, 8},
    {2, 4, 6},
    {5, 7, 8}
};
static const int perms3[6][3] = {
    {0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}
};

static int count_faces(const int rho[48]) {
    uint64_t vis = 0;
    int faces = 0;
    for (int d = 0; d < 48; d++) {
        if (!((vis >> d) & 1ULL)) {
            faces++;
            int cur = d;
            while (!((vis >> cur) & 1ULL)) {
                vis |= (1ULL << cur);
                cur = rho[cur ^ 1];
            }
        }
    }
    return faces;
}

int main(void) {
    int rho[48];
    for (int i = 0; i < 6; i++) {
        int d1 = (i*4 + 0)*2 + 0;
        int d2 = (((i+5)%6)*4 + 3)*2 + 1;
        rho[d1] = d2;
        rho[d2] = d1;
    }
    int total_found = 0;
    int p0, p1, p2, p3, p4, p5;
    int pos_i[9], pos_j[9];
    for (p0 = 0; p0 < 6; p0++)
    for (p1 = 0; p1 < 6; p1++)
    for (p2 = 0; p2 < 6; p2++)
    for (p3 = 0; p3 < 6; p3++)
    for (p4 = 0; p4 < 6; p4++)
    for (p5 = 0; p5 < 6; p5++) {
        int ps[6] = {p0, p1, p2, p3, p4, p5};
        for (int e = 0; e < 6; e++) {
            for (int k = 0; k < 3; k++) {
                int cid = edge_cids[e][perms3[ps[e]][k]];
                if (cross_pairs[cid][0] == e) pos_i[cid] = k;
                else pos_j[cid] = k;
            }
        }
        int di_in[9], di_out[9], dj_in[9], dj_out[9];
        for (int c = 0; c < 9; c++) {
            int i = cross_pairs[c][0], j = cross_pairs[c][1];
            di_in[c]  = (i*4 + pos_i[c])*2 + 1;
            di_out[c] = (i*4 + pos_i[c] + 1)*2 + 0;
            dj_in[c]  = (j*4 + pos_j[c])*2 + 1;
            dj_out[c] = (j*4 + pos_j[c] + 1)*2 + 0;
        }
        for (int smask = 0; smask < 256; smask++) {
            int full_s = (smask << 1) | 1;
            for (int c = 0; c < 9; c++) {
                int a = di_in[c], b = di_out[c], x = dj_in[c], y = dj_out[c];
                if ((full_s >> c) & 1) {
                    rho[a] = x; rho[x] = b; rho[b] = y; rho[y] = a;
                } else {
                    rho[a] = y; rho[y] = b; rho[b] = x; rho[x] = a;
                }
            }
            int f = count_faces(rho);
            if (f == 11) {
                total_found++;
                if (total_found <= 6) {
                    printf("C6 thrackle #%d: orders=(%d,%d,%d,%d,%d,%d) signs=0x%03x\n",
                           total_found, p0,p1,p2,p3,p4,p5, full_s);
                }
            }
        }
    }
    printf("TOTAL SPHERICAL C_6 THRACKLES (with sign[0]=+1): %d (so total / 12 dihedral = %.2f)\n",
           total_found, total_found / 12.0);
    return 0;
}
