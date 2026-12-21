#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

// Fast exact combinatorial planar map on S^2 for thrackle C_6 · C_{2b}.
#define MAXD 1024
#define MAXF 512

typedef struct {
    int nd;          // number of darts (2 * num_segs)
    int rho[MAXD];   // vertex rotation
    int el[MAXD/2];  // edge label of segment s = d>>1
} Map;

static const int cross_pairs[9][2] = {{0,2},{0,3},{0,4},{1,3},{1,4},{1,5},{2,4},{2,5},{3,5}};
static const int edge_cids[6][3]   = {{0,1,2},{3,4,5},{0,6,7},{1,3,8},{2,4,6},{5,7,8}};
static const int perms3[6][3]      = {{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};

static void build_c6_map(Map *M, const int ps[6], int full_s) {
    M->nd = 48;
    for (int s = 0; s < 24; s++) M->el[s] = s / 4;
    for (int i = 0; i < 6; i++) {
        int d1 = (i*4)*2;
        int d2 = (((i+5)%6)*4 + 3)*2 + 1;
        M->rho[d1] = d2; M->rho[d2] = d1;
    }
    int pos_i[9], pos_j[9];
    for (int e = 0; e < 6; e++) {
        for (int k = 0; k < 3; k++) {
            int cid = edge_cids[e][perms3[ps[e]][k]];
            if (cross_pairs[cid][0] == e) pos_i[cid] = k;
            else pos_j[cid] = k;
        }
    }
    for (int c = 0; c < 9; c++) {
        int i = cross_pairs[c][0], j = cross_pairs[c][1];
        int a = (i*4 + pos_i[c])*2 + 1;
        int b = (i*4 + pos_i[c] + 1)*2;
        int x = (j*4 + pos_j[c])*2 + 1;
        int y = (j*4 + pos_j[c] + 1)*2;
        if ((full_s >> c) & 1) {
            M->rho[a] = x; M->rho[x] = b; M->rho[b] = y; M->rho[y] = a;
        } else {
            M->rho[a] = y; M->rho[y] = b; M->rho[b] = x; M->rho[x] = a;
        }
    }
}

typedef struct {
    int nf;
    int fstart[MAXF+1];
    int fdarts[MAXD];
    int d2f[MAXD];
} Faces;

static void compute_faces(const Map *M, Faces *F) {
    uint8_t vis[MAXD];
    memset(vis, 0, M->nd);
    F->nf = 0;
    int pos = 0;
    for (int d = 0; d < M->nd; d++) {
        if (!vis[d]) {
            int fid = F->nf++;
            F->fstart[fid] = pos;
            int cur = d;
            while (!vis[cur]) {
                vis[cur] = 1;
                F->d2f[cur] = fid;
                F->fdarts[pos++] = cur;
                cur = M->rho[cur ^ 1];
            }
        }
    }
    F->fstart[F->nf] = pos;
}

static int verify_sphere(const Map *M, const Faces *F) {
    uint8_t vis[MAXD];
    memset(vis, 0, M->nd);
    int V = 0;
    for (int d = 0; d < M->nd; d++) {
        if (!vis[d]) {
            V++;
            int cur = d;
            while (!vis[cur]) { vis[cur] = 1; cur = M->rho[cur]; }
        }
    }
    return (V - (M->nd / 2) + F->nf == 2);
}

static int rho_prev(const Map *M, int x) {
    int cur = x;
    while (M->rho[cur] != x) cur = M->rho[cur];
    return cur;
}

// Insert a path starting just before start_dart_after (i.e. inside face d2f[start_dart_after])
// crossing darts cross[0..k-1], with new edge label new_lbl.
// Outputs end_bwd (the degree-1 endpoint dart) and c0_fwd (the first dart at start vertex).
static void insert_path(const Map *src, Map *dst, int start_dart_after, const int *cross, int k, int new_lbl, int *end_bwd_out, int *c0_fwd_out) {
    *dst = *src;
    int seg_fwd[64], seg_bwd[64];
    for (int i = 0; i <= k; i++) {
        int s = dst->nd / 2;
        dst->el[s] = new_lbl;
        seg_fwd[i] = 2*s;
        seg_bwd[i] = 2*s + 1;
        dst->nd += 2;
    }
    int ps = rho_prev(dst, start_dart_after);
    dst->rho[ps] = seg_fwd[0];
    dst->rho[seg_fwd[0]] = start_dart_after;
    dst->rho[seg_bwd[k]] = seg_bwd[k];
    for (int idx = 0; idx < k; idx++) {
        int d = cross[idx];
        int lbl = dst->el[d >> 1];
        int s_new = dst->nd / 2;
        dst->el[s_new] = lbl;
        int d_fwd = 2*s_new;
        int d_v   = 2*s_new + 1;
        dst->nd += 2;
        int d_opp = d ^ 1;
        if (dst->rho[d_opp] == d_opp) {
            dst->rho[d_v] = d_v;
        } else {
            int pv = rho_prev(dst, d_opp);
            dst->rho[pv] = d_v;
            dst->rho[d_v] = dst->rho[d_opp];
        }
        int c_in = seg_bwd[idx], c_out = seg_fwd[idx+1];
        dst->rho[d_opp] = c_in;
        dst->rho[c_in]  = d_fwd;
        dst->rho[d_fwd] = c_out;
        dst->rho[c_out] = d_opp;
    }
    *end_bwd_out = seg_bwd[k];
    *c0_fwd_out  = seg_fwd[0];
}

// Generic dual path enumerator with callback
typedef void (*PathCB)(int end_f, const int *dseq, int k, void *ctx);

typedef struct {
    const Map *M;
    const Faces *F;
    uint32_t target_mask;
    uint32_t forbid_mask;
    int target_end_f; // -1 if any
    int dseq[32];
    PathCB cb;
    void *ctx;
} DualDFS;

static void dfs_dual(DualDFS *D, int cur_f, uint32_t used, int depth) {
    if (used == D->target_mask) {
        if (D->target_end_f < 0 || cur_f == D->target_end_f) {
            D->cb(cur_f, D->dseq, depth, D->ctx);
        }
        return;
    }
    int a = D->F->fstart[cur_f], b = D->F->fstart[cur_f+1];
    for (int i = a; i < b; i++) {
        int d = D->F->fdarts[i];
        int lbl = D->M->el[d >> 1];
        uint32_t bit = 1u << lbl;
        if ((bit & D->forbid_mask) || (bit & used) || !(bit & D->target_mask)) continue;
        D->dseq[depth] = d;
        dfs_dual(D, D->F->d2f[d ^ 1], used | bit, depth + 1);
    }
}

// Multi-stage driver:
// Stage 0: f_0 (lbl 6), crosses {1,2,3,4}
// Stage 1: f_last (lbl 7), adjacent to f_0 at v0, crosses {1,2,3,4}
// Stage 2: f_1 (lbl 8), from w1, crosses {0..5, 7}
// Stage 3: f_pen (lbl 9), from wlast, crosses {0..5, 6, 8}  <-- UNIVERSAL 4-EDGE CONFIG FOR ALL C_6 · C_{2b} (b>=3)!!
// Stage 4 (C6·C6): f_2 (lbl 10) from w2 crosses {0..5,6,7,9}, then f_3 (lbl 11) from w3 to wpen crosses {0..5,6,7,8}!

static long long cnt_f0, cnt_f0fl, cnt_f1, cnt_4edge, cnt_f2, cnt_c6c6;
// Also test C_6 · C_8!
static long long cnt_c6c8;

typedef struct { Map M; int w1_d, wlast_d, w2_d, wpen_d, w3_d; int f0_start_d; } State;

static void cb_f3_c6c6(int end_f, const int *dseq, int k, void *ctx) {
    (void)end_f; (void)dseq; (void)k; (void)ctx;
    cnt_c6c6++;
}

static void cb_f2_c6c6(int end_f, const int *dseq, int k, void *ctx) {
    (void)end_f;
    State *S = (State*)ctx;
    Map M5; int w3_d, tmp;
    insert_path(&S->M, &M5, S->w2_d, dseq, k, 10, &w3_d, &tmp);
    Faces F5; compute_faces(&M5, &F5);
    if (!verify_sphere(&M5, &F5)) return;
    cnt_f2++;
    DualDFS D = { &M5, &F5, ((1u<<6)-1) | (1u<<6) | (1u<<7) | (1u<<8), (1u<<9)|(1u<<10), F5.d2f[S->wpen_d], {0}, cb_f3_c6c6, NULL };
    dfs_dual(&D, F5.d2f[w3_d], 0, 0);
}

static void cb_fpen(int end_f, const int *dseq, int k, void *ctx) {
    (void)end_f;
    State *S = (State*)ctx;
    Map M4; int wpen_d, tmp;
    insert_path(&S->M, &M4, S->wlast_d, dseq, k, 9, &wpen_d, &tmp);
    Faces F4; compute_faces(&M4, &F4);
    if (!verify_sphere(&M4, &F4)) return;
    cnt_4edge++;
    State S4 = *S; S4.M = M4; S4.wpen_d = wpen_d;
    // Check C6 · C6 completion
    DualDFS D = { &M4, &F4, ((1u<<6)-1) | (1u<<6) | (1u<<7) | (1u<<9), (1u<<8), -1, {0}, cb_f2_c6c6, &S4 };
    dfs_dual(&D, F4.d2f[S->w2_d], 0, 0);
}

static void cb_f1(int end_f, const int *dseq, int k, void *ctx) {
    (void)end_f;
    State *S = (State*)ctx;
    Map M3; int w2_d, tmp;
    insert_path(&S->M, &M3, S->w1_d, dseq, k, 8, &w2_d, &tmp);
    Faces F3; compute_faces(&M3, &F3);
    if (!verify_sphere(&M3, &F3)) return;
    cnt_f1++;
    State S3 = *S; S3.M = M3; S3.w2_d = w2_d;
    // Universal 4th edge f_{2b-2} from wlast_d crossing {0..5, 6(f0), 8(f1)}, NOT 7(flast)
    DualDFS D = { &M3, &F3, ((1u<<6)-1) | (1u<<6) | (1u<<8), (1u<<7), -1, {0}, cb_fpen, &S3 };
    dfs_dual(&D, F3.d2f[S->wlast_d], 0, 0);
}

static void cb_flast(int end_f, const int *dseq, int k, void *ctx) {
    (void)end_f;
    State *S = (State*)ctx;
    Map M2; int wlast_d, tmp;
    insert_path(&S->M, &M2, S->f0_start_d, dseq, k, 7, &wlast_d, &tmp);
    Faces F2; compute_faces(&M2, &F2);
    if (!verify_sphere(&M2, &F2)) return;
    cnt_f0fl++;
    State S2 = *S; S2.M = M2; S2.wlast_d = wlast_d;
    // f_1 from w1_d crossing {0..5, 7(flast)}, NOT 6(f0)
    DualDFS D = { &M2, &F2, ((1u<<6)-1) | (1u<<7), (1u<<6), -1, {0}, cb_f1, &S2 };
    dfs_dual(&D, F2.d2f[S->w1_d], 0, 0);
}

typedef struct { const Map *M0; int start_d; } Ctx0;
static void cb_f0(int end_f, const int *dseq, int k, void *ctx) {
    (void)end_f;
    Ctx0 *C = (Ctx0*)ctx;
    Map M1; int w1_d, f0_start_d;
    insert_path(C->M0, &M1, C->start_d, dseq, k, 6, &w1_d, &f0_start_d);
    Faces F1; compute_faces(&M1, &F1);
    if (!verify_sphere(&M1, &F1)) return;
    cnt_f0++;
    State S1; S1.M = M1; S1.w1_d = w1_d; S1.f0_start_d = f0_start_d;
    // f_last starts at f0_start_d (adjacent to f_0 at v_0; swapping f0<->flast covers the other side of f_0)
    // WAIT: what if f_0 and f_last are on OPPOSITE sides of e_0 and e_5 at v_0?!
    // At v_0, e_0 (dart 0) and e_5 (dart 47) divide the cyclic order around v_0 into TWO corners!
    // We MUST test BOTH corners for f_last: corner f0_start_d (same sector as f_0) AND the OTHER sector!
    int other_sector = (C->start_d == 0) ? 47 : 0;
    int corners[2] = { f0_start_d, other_sector };
    for (int ci = 0; ci < 2; ci++) {
        S1.f0_start_d = corners[ci];
        DualDFS D = { &M1, &F1, (1u<<1)|(1u<<2)|(1u<<3)|(1u<<4), (1u<<0)|(1u<<5)|(1u<<6), -1, {0}, cb_flast, &S1 };
        dfs_dual(&D, F1.d2f[corners[ci]], 0, 0);
    }
}

int main() {
    FILE *fp = fopen(".scratch/thrackle57/c6_all.txt", "r");
    int lines[8][7];
    for (int i = 0; i < 8; i++)
        for (int j = 0; j < 7; j++) fscanf(fp, "%d", &lines[i][j]);
    fclose(fp);
    int idxs[3] = {0, 1, 5};
    const char *names[3] = {"Type I (#1)", "Type II (#2)", "Type III (#6)"};
    for (int t = 0; t < 3; t++) {
        Map M0; build_c6_map(&M0, lines[idxs[t]], lines[idxs[t]][6]);
        Faces F0; compute_faces(&M0, &F0);
        cnt_f0 = cnt_f0fl = cnt_f1 = cnt_4edge = cnt_f2 = cnt_c6c6 = 0;
        int starts[2] = {0, 47};
        for (int si = 0; si < 2; si++) {
            Ctx0 C = { &M0, starts[si] };
            DualDFS D = { &M0, &F0, (1u<<1)|(1u<<2)|(1u<<3)|(1u<<4), (1u<<0)|(1u<<5), -1, {0}, cb_f0, &C };
            dfs_dual(&D, F0.d2f[starts[si]], 0, 0);
        }
        printf("%-14s: f0=%lld, (f0,fl)=%lld, f1=%lld, 4-edge(ALL 2b>=6)=%lld, f2=%lld, C6·C6=%lld\n",
               names[t], cnt_f0, cnt_f0fl, cnt_f1, cnt_4edge, cnt_f2, cnt_c6c6);
        fflush(stdout);
    }
    return 0;
}
