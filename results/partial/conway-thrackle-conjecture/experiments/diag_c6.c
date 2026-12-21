#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define MAXD 1024
#define MAXF 512

typedef struct {
    int nd;
    int rho[MAXD];
    int el[MAXD/2];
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
            int steps = 0;
            while (!vis[cur]) {
                vis[cur] = 1;
                F->d2f[cur] = fid;
                F->fdarts[pos++] = cur;
                cur = M->rho[cur ^ 1];
                if (++steps > M->nd + 5) { fprintf(stderr, "INF LOOP in compute_faces!\n"); exit(1); }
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
            int steps = 0;
            while (!vis[cur]) {
                vis[cur] = 1; cur = M->rho[cur];
                if (++steps > M->nd + 5) { fprintf(stderr, "INF LOOP in verify_sphere!\n"); exit(1); }
            }
        }
    }
    return (V - (M->nd / 2) + F->nf == 2);
}

static int rho_prev(const Map *M, int x) {
    int cur = x, steps = 0;
    while (M->rho[cur] != x) {
        cur = M->rho[cur];
        if (++steps > M->nd + 5) { fprintf(stderr, "INF LOOP in rho_prev(x=%d)!\n", x); exit(1); }
    }
    return cur;
}

// WAIT A SECOND!! CHECK insert_path CAREFULLY!!
// When splitting edge d = (u -> v), d_opp = d^1 = (v -> u).
// Before split: at vertex v, cycle is ... -> pv -> d_opp -> nxt -> ...
// After split into d=(u->X), d_opp=(X->u), d_fwd=(X->v), d_v=(v->X):
//   At vertex v: replace d_opp with d_v! So pv -> d_v -> nxt (unless d_opp was alone at v, i.e., rho[d_opp]==d_opp, then rho[d_v]=d_v).
//   HOLD ON!! WHAT IF d_v REPLACES d_opp AT v, AND LATER WE ALSO SPLIT ANOTHER EDGE OR WHAT IF d_opp WAS start_dart_after?!
//   Even more importantly: CHECK ORIENTATION OF CROSSING AT X!
//   Let's check: face f = d2f[d] walks ... -> prev_d -> d -> rho[d^1] -> ...
//   Wait: face f is entered along d, then at v turns to rho[d^1].
//   When curve crosses d FROM face f = d2f[d] INTO face f' = d2f[d^1]:
//   - On the f side, the edge d has vertex u on the LEFT? Wait: follow boundary of f:
//     u --d--> v --rho[d^1]--> ...
//     If f is on the LEFT of d (counterclockwise face boundary? Let's check: in standard map,
//     rho is CCW at vertex, then d followed by rho[d^1] turns LEFT around v if d^1 points away from v...
//     Wait: at v, d^1 points back toward u. Rotating CCW from d^1 goes to the dart on the RIGHT of d!
//     So face(d) is on the RIGHT of d (clockwise boundary)!
//     Then if curve comes FROM face(d) (RIGHT of d) and goes TO face(d^1) (LEFT of d):
//     Looking at crossing X from above, going CCW around X:
//       - d_opp points to u (backward along d)
//       - c_in points back into face(d) (which is on the RIGHT of d, i.e., CW from d_fwd = CCW from d_opp!)
//       WAIT: if d goes South->North (u=S, v=N), RIGHT of d is East, LEFT of d is West!
//       Going CCW around X: North(d_fwd) -> West(c_out) -> South(d_opp) -> East(c_in) -> North(d_fwd)!!
//       Let's check face cycle with rho[d_opp] = c_in, rho[c_in] = d_fwd, rho[d_fwd] = c_out, rho[c_out] = d_opp:
//         Wait: face containing d: after d comes rho[d^1] = rho[d_opp] = c_in! (S->X then X->East = RIGHT of d!) YES!
//         After c_out^1 = seg_bwd[idx+1]? No, c_in = seg_bwd[idx], c_in^1 = seg_fwd[idx] arrives at X from East!
//         After seg_fwd[idx] comes rho[c_in] = d_fwd (X->North)! That's the OTHER half of face(d) (East -> X -> North)! YES!
//         After d_v (North->X): d_v^1 = d_fwd, so next is rho[d_fwd] = c_out (X->West)! That's face(d^1) (LEFT of d)! YES!
//         After seg_bwd[idx+1] (West->X): its twin is c_out, next is rho[c_out] = d_opp (X->South)! That's face(d^1) (West->X->South)! YES!
//     SO THE CROSSING ROTATION AT X IS 100% TOPOLOGICALLY EXACT!!
//     THEN WHY DID ext_c6 HANG?! Let's check by printing stage counts!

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

typedef void (*PathCB)(int end_f, const int *dseq, int k, void *ctx);
typedef struct {
    const Map *M; const Faces *F;
    uint32_t target_mask, forbid_mask;
    int target_end_f;
    int dseq[32];
    PathCB cb; void *ctx;
} DualDFS;

static void dfs_dual(DualDFS *D, int cur_f, uint32_t used, int depth) {
    if (used == D->target_mask) {
        if (D->target_end_f < 0 || cur_f == D->target_end_f)
            D->cb(cur_f, D->dseq, depth, D->ctx);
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

static long long cnt_f0, cnt_f0fl, cnt_f1, cnt_4edge;
typedef struct { Map M; int w1_d, wlast_d, w2_d; int f0_start_d; } State;

static void cb_fpen(int end_f, const int *dseq, int k, void *ctx) {
    (void)end_f;
    State *S = (State*)ctx;
    Map M4; int wpen_d, tmp;
    insert_path(&S->M, &M4, S->wlast_d, dseq, k, 9, &wpen_d, &tmp);
    Faces F4; compute_faces(&M4, &F4);
    if (!verify_sphere(&M4, &F4)) return;
    cnt_4edge++;
}

static void cb_f1(int end_f, const int *dseq, int k, void *ctx) {
    (void)end_f;
    State *S = (State*)ctx;
    Map M3; int w2_d, tmp;
    insert_path(&S->M, &M3, S->w1_d, dseq, k, 8, &w2_d, &tmp);
    Faces F3; compute_faces(&M3, &F3);
    if (!verify_sphere(&M3, &F3)) return;
    cnt_f1++;
    if (cnt_f1 <= 5) { printf("  reached f1 #%lld (nd=%d, nf=%d)\n", cnt_f1, M3.nd, F3.nf); fflush(stdout); }
    State S3 = *S; S3.M = M3; S3.w2_d = w2_d;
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
    if (cnt_f0fl <= 5) { printf("  reached (f0,fl) #%lld (nd=%d, nf=%d)\n", cnt_f0fl, M2.nd, F2.nf); fflush(stdout); }
    State S2 = *S; S2.M = M2; S2.wlast_d = wlast_d;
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
    printf(" f0 #%lld (start_d=%d, nd=%d, nf=%d)\n", cnt_f0, C->start_d, M1.nd, F1.nf); fflush(stdout);
    State S1; S1.M = M1; S1.w1_d = w1_d;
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
        printf("=== %s (nf=%d, sphere=%d) ===\n", names[t], F0.nf, verify_sphere(&M0, &F0)); fflush(stdout);
        cnt_f0 = cnt_f0fl = cnt_f1 = cnt_4edge = 0;
        int starts[2] = {0, 47};
        for (int si = 0; si < 2; si++) {
            Ctx0 C = { &M0, starts[si] };
            DualDFS D = { &M0, &F0, (1u<<1)|(1u<<2)|(1u<<3)|(1u<<4), (1u<<0)|(1u<<5), -1, {0}, cb_f0, &C };
            dfs_dual(&D, F0.d2f[starts[si]], 0, 0);
        }
        printf("RESULT %-14s: f0=%lld, (f0,fl)=%lld, f1=%lld, 4-edge(ALL 2b>=6)=%lld\n",
               names[t], cnt_f0, cnt_f0fl, cnt_f1, cnt_4edge);
        fflush(stdout);
    }
    return 0;
}
