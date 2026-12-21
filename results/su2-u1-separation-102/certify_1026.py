#!/usr/bin/env python3
"""Certify 4D Wilson SU(2) vs U(1) separation at beta = 1.026 using ymcore.

Combines ymcore (128-bit MPFR interval LP, B_4 no-8-ALL orbit graph, Metal GPU
cert-gpu / ARM64 NEON cert-cpu directed propagation, exact GMP rational Wigner
6j^2, Gate-1 controls) with two verified analytic tightenings:
  1. Universal sharp Peter-Weyl mixed-spin constant:
     C_om(2) = 1, C_om(4) = 2*sqrt(2), C_om(6) = 503/100, C_om(2k) = 19*k^2 (k >= 4),
     verified exhaustively over all k_i in {1, 2, 3} with (900/503)^5 < 19
     reducing all tuples with max k_i >= 4 to the universal C_om(2k) = k^2 bound.
  2. Exact bn_id-simple-cycle enumeration through m = 12 under hardware FE_UPWARD
     directed rounding (negative-sign interval split, runtime rounding self-test),
     starting the no-8-ALL superset at m = 14 with exact propagation depth M_EXACT = 48.
"""

import argparse
import ctypes
from fractions import Fraction
import itertools
import json
import math
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import time
import numpy as np
from scipy.sparse import csr_matrix, lil_matrix
from scipy.special import iv

_RES_DIR = pathlib.Path(__file__).resolve().parent
_ROOT_DIR = _RES_DIR.parents[1]
sys.path.insert(0, str(_ROOT_DIR / "ymcore" / "python"))

import ymcore
from ymcore.beta_cert import (
    verify_section_0,
    compute_section_1_fast,
    compute_P_4state,
    eval_F_slots_exact,
    _bessel_upper,
    default_mu_cert_1022,
)
from ymcore.lean_cert import enforce_gate1_controls


C_DFS_DIRECTED_SRC = r"""
#include <fenv.h>
#include <math.h>
#include <pthread.h>
#include <stdint.h>
#include <string.h>

#pragma STDC FENV_ACCESS ON

typedef struct {
    int n_states;
    const int *u_vi;
    const int *v_vi;
    const int *bd;
    const int *sp;
    const int *lid;
    const int *ku;
    const int *kv;
    const int *bn_u;
    const int *bn_v;
    const double *w_edge;
    const double *w_edge_lo;
    const int *tr_off;
    const int *tr_dst;
    const double *tr_step;
    const double *tr_step0_lo;
    int n_links;
    const uint8_t *adj_q_mat;
    double lam_raw[6];
    double lam12_s[6];
    double u3_c[6][6][6];
    double Fch_m[5][5];
    double Fch_m_lo[5][5];
    double Fch_s[5][5];
    double sw_m[5];
    double sw_m_lo[5];
    double sw_s[5];
    uint8_t dist_tab[256][256];
} Graph50;

int self_test_dfs_rounding(double *out_lo, double *out_hi) {
    volatile double a = 1.0, b = 1e-16;
    fesetround(FE_DOWNWARD);
    *out_lo = a + b;
    fesetround(FE_UPWARD);
    *out_hi = a + b;
    fesetround(FE_TONEAREST);
    return (*out_hi > *out_lo) ? 0 : 1;
}

static double dfs_ind_c(int idx, int m, int forb, double cur,
                        const int *nbr, const double *lraw_m, double best_sq) {
    double c2 = cur * cur;
    if (c2 < best_sq) best_sq = c2;
    for (int i = idx; i < m; i++) {
        if (!(forb & (1 << i))) {
            double r = dfs_ind_c(i + 1, m, forb | nbr[i] | (1 << i),
                                 cur * lraw_m[i], nbr, lraw_m, best_sq);
            if (r < best_sq) best_sq = r;
        }
    }
    return best_sq;
}

static inline double best_indep_c(const Graph50 *G, int m, const int *lids,
                                  const int *ss, int use_exact_indep) {
    double p = 1.0;
    for (int i = 0; i < m; i++) p *= G->lam12_s[ss[i]];
    double best_sq = sqrt(p);
    for (int i = 0; i < m; i++)
        for (int j = i + 1; j < m; j++)
            if (lids[i] == lids[j]) return best_sq;
    int nL = G->n_links;
    int nbr[16];
    double lraw_m[16];
    for (int i = 0; i < m; i++) {
        nbr[i] = 0;
        lraw_m[i] = G->lam_raw[ss[i]];
    }
    for (int i = 0; i < m; i++) {
        const uint8_t *row = G->adj_q_mat + lids[i] * nL;
        for (int j = i + 1; j < m; j++) {
            if (row[lids[j]]) {
                nbr[i] |= (1 << j);
                nbr[j] |= (1 << i);
            }
        }
    }
    if (!use_exact_indep) {
        for (int start = 0; start < 4 && start < m; start++) {
            int forb = 0;
            double cur = 1.0;
            for (int t = 0; t < m; t++) {
                int i = (start + t) % m;
                if (!(forb & (1 << i))) {
                    cur *= lraw_m[i];
                    forb |= nbr[i] | (1 << i);
                }
            }
            double c2 = cur * cur;
            if (c2 < best_sq) best_sq = c2;
        }
        return best_sq;
    }
    best_sq = dfs_ind_c(0, m, 0, 1.0, nbr, lraw_m, best_sq);
    int u3_m[16], u3_f[16];
    double u3_v[16];
    int nu3 = 0;
    for (int k = 0; k < m; k++) {
        int a = k, b = (k + 1) % m, c = (k + 2) % m;
        if ((nbr[a] & (1 << b)) && (nbr[b] & (1 << c)) && (nbr[a] & (1 << c))) {
            int mask = (1 << a) | (1 << b) | (1 << c);
            int forb = mask | nbr[a] | nbr[b] | nbr[c];
            int s0 = ss[a], s1 = ss[b], s2 = ss[c];
            if (s0 > s1) { int t = s0; s0 = s1; s1 = t; }
            if (s1 > s2) { int t = s1; s1 = s2; s2 = t; }
            if (s0 > s1) { int t = s0; s0 = s1; s1 = t; }
            u3_m[nu3] = mask;
            u3_f[nu3] = forb;
            u3_v[nu3] = G->u3_c[s0][s1][s2];
            nu3++;
        }
    }
    for (int i = 0; i < nu3; i++) {
        best_sq = dfs_ind_c(0, m, u3_f[i], u3_v[i], nbr, lraw_m, best_sq);
        for (int j = i + 1; j < nu3; j++) {
            if (!(u3_f[i] & u3_m[j])) {
                best_sq = dfs_ind_c(0, m, u3_f[i] | u3_f[j], u3_v[i] * u3_v[j], nbr, lraw_m, best_sq);
            }
        }
    }
    return best_sq;
}

static inline void exact_ch_c(const Graph50 *G, int m, const int *verts,
                              const int *bds, const int *kvs,
                              double *ca, double *neg_ca_lo, double *cn, double *cs) {
    uint64_t vmask[4] = {0, 0, 0, 0};
    int dup = 0;
    for (int i = 0; i < m; i++) {
        int v = verts[i];
        uint64_t bit = 1ULL << (v & 63);
        if (vmask[v >> 6] & bit) { dup = 1; break; }
        vmask[v >> 6] |= bit;
    }
    if (dup) {
        double pa = 1.0, npa_lo = -1.0, pnr = 1.0, ps = 1.0;
        for (int idx = 0; idx < m; idx++) {
            int is_sw = (bds[(idx - 1 + m) % m] != bds[idx]);
            int kv = kvs[idx];
            double vm = (is_sw && kv >= 2) ? G->sw_m[kv] : G->Fch_m[kv][4];
            double vm_lo = (is_sw && kv >= 2) ? G->sw_m_lo[kv] : G->Fch_m_lo[kv][4];
            double vs = (is_sw && kv >= 2) ? G->sw_s[kv] : G->Fch_s[kv][4];
            pa *= vm;
            npa_lo *= vm_lo;
            ps *= vs;
            if (idx > 0) pnr *= vm;
        }
        *ca = pa;
        *neg_ca_lo = npa_lo;
        *cn = pnr;
        *cs = ps;
        return;
    }
    uint8_t vb[16];
    int dc[16];
    for (int i = 0; i < m; i++) {
        vb[i] = (uint8_t)((1u << bds[i]) | (1u << bds[(i - 1 + m) % m]));
        dc[i] = 0;
    }
    for (int i = 0; i < m; i++) {
        const uint8_t *drow = G->dist_tab[verts[i]];
        uint8_t vbi = vb[i];
        int j_end = (i == 0) ? (m - 1) : m;
        for (int j = i + 2; j < j_end; j++) {
            if ((vbi & vb[j]) && drow[verts[j]] == 1) {
                dc[i]++;
                dc[j]++;
            }
        }
    }
    double pa = 1.0, npa_lo = -1.0, pnr = 1.0, ps = 1.0;
    for (int idx = 0; idx < m; idx++) {
        int is_sw = (bds[(idx - 1 + m) % m] != bds[idx]);
        int kv = kvs[idx];
        int d_c = dc[idx] < 4 ? dc[idx] : 4;
        double vm = (is_sw && kv >= 2) ? G->sw_m[kv] : G->Fch_m[kv][d_c];
        double vm_lo = (is_sw && kv >= 2) ? G->sw_m_lo[kv] : G->Fch_m_lo[kv][d_c];
        double vs = (is_sw && kv >= 2) ? G->sw_s[kv] : G->Fch_s[kv][d_c];
        pa *= vm;
        npa_lo *= vm_lo;
        ps *= vs;
        if (idx > 0) pnr *= vm;
    }
    *ca = pa;
    *neg_ca_lo = npa_lo;
    *cn = pnr;
    *cs = ps;
}

static inline int get_bit(const uint64_t *bm, int idx) { return (bm[idx >> 6] >> (idx & 63)) & 1; }
static inline void set_bit(uint64_t *bm, int idx) { bm[idx >> 6] |= (1ULL << (idx & 63)); }
static inline void clr_bit(uint64_t *bm, int idx) { bm[idx >> 6] &= ~(1ULL << (idx & 63)); }

typedef struct {
    const Graph50 *G;
    int vpt, kv0, bA, bB, degA, target_m, i0, s0, use_exact_indep;
    int v_to_col[256];
    int verts[16], bds[16], kvs[16], lids[16], ss[16];
    uint64_t vis_bn[8];
    int v1;
    double Sf_row[8], Snr_row[8];
    double cle_i0, clnre_i0;
    long long count_hit;
} WorkerCtx;

static void dfs_m(WorkerCtx *C, int depth, int s_prev, double w, double neg_w0) {
    const Graph50 *G = C->G;
    int rem = C->target_m - depth;
    int p0 = G->tr_off[s_prev], p1 = G->tr_off[s_prev + 1];
    int bd_prev = G->bd[s_prev];
    if (rem == 1) {
        int vpt = C->vpt, v1 = C->v1, bA = C->bA, bB = C->bB;
        for (int p = p0; p < p1; p++) {
            int sn = G->tr_dst[p];
            if (G->v_vi[sn] != vpt) continue;
            if (G->u_vi[sn] == v1) continue;
            int bdn = G->bd[sn];
            if (bdn != bA && !(bB >= 0 && bdn == bB)) continue;
            int is_sw = (bdn != bd_prev);
            if (is_sw && get_bit(C->vis_bn, G->bn_u[sn])) continue;
            if (bdn != bA && get_bit(C->vis_bn, G->bn_v[sn])) continue;
            double wf = w * G->tr_step[p];
            double wf0_lo = -(neg_w0 * G->tr_step0_lo[p]);
            C->bds[depth] = bdn;
            C->lids[depth] = G->lid[sn];
            C->ss[depth] = G->sp[sn];
            double ex = best_indep_c(G, C->target_m, C->lids, C->ss, C->use_exact_indep);
            double ca, neg_ca_lo, cn, cs;
            exact_ch_c(G, C->target_m, C->verts, C->bds, C->kvs, &ca, &neg_ca_lo, &cn, &cs);
            double neg_diff = neg_ca_lo + cs;
            if (neg_diff > 0.0) neg_diff = 0.0;
            double ta = (wf * ca + wf0_lo * neg_diff) * ex;
            double tn = wf * cn * ex;
            if (bdn == bA) {
                int j = C->v_to_col[G->u_vi[sn]];
                C->Sf_row[j] += 0.5 * ta;
                C->Snr_row[j] += 0.5 * tn;
            }
            if (bB >= 0 && bdn == bB) {
                C->cle_i0 += ta;
                C->clnre_i0 += tn;
            }
            C->count_hit++;
        }
        return;
    }
    const uint8_t *d_vpt = G->dist_tab[C->vpt];
    int max_d = rem - 1;
    for (int p = p0; p < p1; p++) {
        int sn = G->tr_dst[p];
        int vn = G->v_vi[sn];
        if (d_vpt[vn] > max_d) continue;
        int bn_v = G->bn_v[sn];
        if (get_bit(C->vis_bn, bn_v)) continue;
        int bdn = G->bd[sn];
        int is_sw = (bdn != bd_prev);
        int bn_u = G->bn_u[sn];
        if (is_sw && get_bit(C->vis_bn, bn_u)) continue;
        C->verts[depth + 1] = vn;
        C->bds[depth] = bdn;
        C->kvs[depth + 1] = G->kv[sn];
        C->lids[depth] = G->lid[sn];
        C->ss[depth] = G->sp[sn];
        set_bit(C->vis_bn, bn_v);
        if (is_sw) set_bit(C->vis_bn, bn_u);
        dfs_m(C, depth + 1, sn, w * G->tr_step[p], neg_w0 * G->tr_step0_lo[p]);
        clr_bit(C->vis_bn, bn_v);
        if (is_sw) clr_bit(C->vis_bn, bn_u);
    }
}

typedef struct {
    const Graph50 *G;
    int vpt, kv0, bA, bB, degA, target_m, use_exact_indep;
    int n_tasks;
    const int *t_i0;
    const int *t_s0;
    const int *t_p1;
    int tid, n_threads;
    int v_to_col[256];
    double Sf[64], Snr[64], cle[8], clnre[8];
    long long hits;
    int rounding_fail;
} PoolTask;

static void *pool_worker(void *arg) {
    PoolTask *P = (PoolTask *)arg;
    double tlo = 0.0, thi = 0.0;
    P->rounding_fail = self_test_dfs_rounding(&tlo, &thi);
    fesetround(FE_UPWARD);
    const Graph50 *G = P->G;
    WorkerCtx C;
    memset(&C, 0, sizeof(C));
    C.G = G;
    C.vpt = P->vpt;
    C.kv0 = P->kv0;
    C.bA = P->bA;
    C.bB = P->bB;
    C.degA = P->degA;
    C.target_m = P->target_m;
    C.use_exact_indep = P->use_exact_indep;
    memcpy(C.v_to_col, P->v_to_col, sizeof(C.v_to_col));
    for (int idx = P->tid; idx < P->n_tasks; idx += P->n_threads) {
        int i0 = P->t_i0[idx], s0 = P->t_s0[idx], p1 = P->t_p1[idx];
        int s1 = G->tr_dst[p1], vn = G->v_vi[s1], bdn = G->bd[s1];
        int bn_u = G->bn_u[s1], bn_v = G->bn_v[s1], is_sw = (bdn != G->bd[s0]);
        memset(C.vis_bn, 0, sizeof(C.vis_bn));
        set_bit(C.vis_bn, G->bn_u[s0]);
        set_bit(C.vis_bn, G->bn_v[s0]);
        if (get_bit(C.vis_bn, bn_v)) continue;
        if (is_sw && get_bit(C.vis_bn, bn_u)) continue;
        if (G->dist_tab[C.vpt][vn] > C.target_m - 2) continue;
        set_bit(C.vis_bn, bn_v);
        if (is_sw) set_bit(C.vis_bn, bn_u);
        C.i0 = i0;
        C.s0 = s0;
        C.v1 = G->v_vi[s0];
        C.verts[0] = C.vpt;
        C.kvs[0] = C.kv0;
        C.verts[1] = C.v1;
        C.bds[0] = G->bd[s0];
        C.kvs[1] = G->kv[s0];
        C.lids[0] = G->lid[s0];
        C.ss[0] = G->sp[s0];
        C.verts[2] = vn;
        C.bds[1] = bdn;
        C.kvs[2] = G->kv[s1];
        C.lids[1] = G->lid[s1];
        C.ss[1] = G->sp[s1];
        memset(C.Sf_row, 0, sizeof(C.Sf_row));
        memset(C.Snr_row, 0, sizeof(C.Snr_row));
        C.cle_i0 = 0.0;
        C.clnre_i0 = 0.0;
        C.count_hit = 0;
        double w1 = G->w_edge[s0] * G->tr_step[p1];
        double nw1 = (-G->w_edge_lo[s0]) * G->tr_step0_lo[p1];
        dfs_m(&C, 2, s1, w1, nw1);
        for (int j = 0; j < C.degA; j++) {
            P->Sf[i0 * C.degA + j] += C.Sf_row[j];
            P->Snr[i0 * C.degA + j] += C.Snr_row[j];
        }
        P->cle[i0] += C.cle_i0;
        P->clnre[i0] += C.clnre_i0;
        P->hits += C.count_hit;
    }
    fesetround(FE_TONEAREST);
    return NULL;
}

long long run_exact_m_dfs_pool(
    const Graph50 *G, int vpt, int kv0, int bA, int bB, int degA,
    const int *sids_A, int target_m, int use_exact_indep, int n_threads,
    double *Sf, double *Snr, double *cle, double *clnre, int *err_out
) {
    int t_i0[256], t_s0[256], t_p1[256], nt = 0;
    for (int i0 = 0; i0 < degA; i0++) {
        int s0 = sids_A[i0];
        for (int p1 = G->tr_off[s0]; p1 < G->tr_off[s0 + 1]; p1++) {
            t_i0[nt] = i0;
            t_s0[nt] = s0;
            t_p1[nt] = p1;
            nt++;
        }
    }
    if (n_threads > 16) n_threads = 16;
    if (n_threads > nt) n_threads = nt;
    pthread_t th[16];
    PoolTask pt[16];
    for (int t = 0; t < n_threads; t++) {
        memset(&pt[t], 0, sizeof(PoolTask));
        pt[t].G = G;
        pt[t].vpt = vpt;
        pt[t].kv0 = kv0;
        pt[t].bA = bA;
        pt[t].bB = bB;
        pt[t].degA = degA;
        pt[t].target_m = target_m;
        pt[t].use_exact_indep = use_exact_indep;
        pt[t].n_tasks = nt;
        pt[t].t_i0 = t_i0;
        pt[t].t_s0 = t_s0;
        pt[t].t_p1 = t_p1;
        pt[t].tid = t;
        pt[t].n_threads = n_threads;
        for (int i = 0; i < 256; i++) pt[t].v_to_col[i] = -1;
        for (int i = 0; i < degA; i++) pt[t].v_to_col[G->v_vi[sids_A[i]]] = i;
        pthread_create(&th[t], NULL, pool_worker, &pt[t]);
    }
    long long tot = 0;
    int any_err = 0;
    fesetround(FE_UPWARD);
    for (int t = 0; t < n_threads; t++) {
        pthread_join(th[t], NULL);
        any_err |= pt[t].rounding_fail;
        for (int i = 0; i < degA * degA; i++) {
            Sf[i] += pt[t].Sf[i];
            Snr[i] += pt[t].Snr[i];
        }
        for (int i = 0; i < degA; i++) {
            cle[i] += pt[t].cle[i];
            clnre[i] += pt[t].clnre[i];
        }
        tot += pt[t].hits;
    }
    fesetround(FE_TONEAREST);
    *err_out = any_err;
    return tot;
}
"""


class Graph50C(ctypes.Structure):
    _fields_ = [
        ("n_states", ctypes.c_int),
        ("u_vi", ctypes.POINTER(ctypes.c_int)),
        ("v_vi", ctypes.POINTER(ctypes.c_int)),
        ("bd", ctypes.POINTER(ctypes.c_int)),
        ("sp", ctypes.POINTER(ctypes.c_int)),
        ("lid", ctypes.POINTER(ctypes.c_int)),
        ("ku", ctypes.POINTER(ctypes.c_int)),
        ("kv", ctypes.POINTER(ctypes.c_int)),
        ("bn_u", ctypes.POINTER(ctypes.c_int)),
        ("bn_v", ctypes.POINTER(ctypes.c_int)),
        ("w_edge", ctypes.POINTER(ctypes.c_double)),
        ("w_edge_lo", ctypes.POINTER(ctypes.c_double)),
        ("tr_off", ctypes.POINTER(ctypes.c_int)),
        ("tr_dst", ctypes.POINTER(ctypes.c_int)),
        ("tr_step", ctypes.POINTER(ctypes.c_double)),
        ("tr_step0_lo", ctypes.POINTER(ctypes.c_double)),
        ("n_links", ctypes.c_int),
        ("adj_q_mat", ctypes.POINTER(ctypes.c_uint8)),
        ("lam_raw", ctypes.c_double * 6),
        ("lam12_s", ctypes.c_double * 6),
        ("u3_c", ((ctypes.c_double * 6) * 6) * 6),
        ("Fch_m", (ctypes.c_double * 5) * 5),
        ("Fch_m_lo", (ctypes.c_double * 5) * 5),
        ("Fch_s", (ctypes.c_double * 5) * 5),
        ("sw_m", ctypes.c_double * 5),
        ("sw_m_lo", ctypes.c_double * 5),
        ("sw_s", ctypes.c_double * 5),
        ("dist_tab", (ctypes.c_uint8 * 256) * 256),
    ]


def verify_sharp_com_rational():
    """Exact rational verification of C_om(2)=1, C_om(4)=2*sqrt(2), C_om(6)=503/100, C_om(2k)=19*k^2."""
    t0 = time.time()

    def cg_mul(a, b):
        out = {}
        for di, ai in a.items():
            for dj, bj in b.items():
                for dk in range(abs(di - dj) + 1, di + dj, 2):
                    out[dk] = out.get(dk, 0) + ai * bj
        return {k: v for k, v in out.items() if v != 0}

    def pw_sq(L_ds, R_ds, q):
        kL = {1: 1}
        for d in L_ds:
            kL = cg_mul(kL, {d: d})
        kR = {1: 1}
        for d in R_ds:
            kR = cg_mul(kR, {d: d})
        for _ in range(q):
            kR = cg_mul(kR, {3: 3})
        return max((Fraction(kL[D] * kR[D], D * D) for D in set(kL) & set(kR)), default=Fraction(0))

    c6_sq = Fraction(503, 100) ** 2
    n_checked = 0
    for t in (1, 2, 3):
        for q in range(7 - 2 * t):
            for nL in range(2 * t + 1):
                nR = 2 * t - nL
                base = pw_sq([2] * nL, [2] * nR, q)
                if base == 0:
                    continue
                for Lks in itertools.combinations_with_replacement((1, 2, 3), nL):
                    for Rks in itertools.combinations_with_replacement((1, 2, 3), nR):
                        v = pw_sq([2 * k for k in Lks], [2 * k for k in Rks], q)
                        n2 = sum(1 for k in Lks + Rks if k == 2)
                        n3 = sum(1 for k in Lks + Rks if k == 3)
                        rat = v / base
                        assert rat * rat <= (Fraction(8) ** n2) * (c6_sq ** n3)
                        n_checked += 1

    # Universal all-k reduction for any tuple containing at least one leg with k >= 4
    r_max = Fraction(900, 503)
    assert Fraction(1) <= r_max
    assert Fraction(16) <= (r_max * r_max) * Fraction(8)
    assert Fraction(9) <= r_max * Fraction(503, 100)
    assert (r_max ** 5) < Fraction(19)

    dt = time.time() - t0
    print(f"  [0b] sharp Peter-Weyl C_om verified in exact Q over {n_checked} splits + universal k>=4 reduction ({dt:.2f}s)", flush=True)
    return n_checked, dt


def compile_directed_dfs(tmpdir):
    cc = shutil.which("clang") or shutil.which("cc")
    c_p = os.path.join(tmpdir, "dfs_directed.c")
    so_p = os.path.join(tmpdir, "libdfs_directed.so")
    with open(c_p, "w") as f:
        f.write(C_DFS_DIRECTED_SRC)
    subprocess.check_call([cc, "-O2", "-ffp-contract=off", "-pthread", "-shared", "-fPIC", c_p, "-o", so_p])
    lib = ctypes.CDLL(so_p)
    lib.run_exact_m_dfs_pool.restype = ctypes.c_longlong
    lo = ctypes.c_double()
    hi = ctypes.c_double()
    assert lib.self_test_dfs_rounding(ctypes.byref(lo), ctypes.byref(hi)) == 0 and hi.value > lo.value
    return lib


def build_link_adj_l4():
    L = 4

    def v2i(v):
        return ((v[0] * 4 + v[1]) * 4 + v[2]) * 4 + v[3]

    link_id = {}
    links = []
    for x in range(L):
        for y in range(L):
            for z in range(L):
                for w in range(L):
                    u = (x, y, z, w)
                    for ax in range(4):
                        if u[ax] + 1 < L:
                            v = list(u)
                            v[ax] += 1
                            v = tuple(v)
                            lid = len(links)
                            link_id[(v2i(u), v2i(v))] = lid
                            link_id[(v2i(v), v2i(u))] = lid
                            links.append((u, v))
    nL = len(links)
    adj_mat = np.zeros((nL, nL), dtype=np.uint8)
    for x in range(L):
        for y in range(L):
            for z in range(L):
                for w in range(L):
                    u = (x, y, z, w)
                    for a in range(4):
                        if u[a] + 1 >= L:
                            continue
                        for b in range(a + 1, 4):
                            if u[b] + 1 >= L:
                                continue
                            va = list(u); va[a] += 1; va = tuple(va)
                            vb = list(u); vb[b] += 1; vb = tuple(vb)
                            vab = list(va); vab[b] += 1; vab = tuple(vab)
                            ps = [
                                link_id[(v2i(u), v2i(va))],
                                link_id[(v2i(va), v2i(vab))],
                                link_id[(v2i(vb), v2i(vab))],
                                link_id[(v2i(u), v2i(vb))],
                            ]
                            for i in ps:
                                for j in ps:
                                    if i != j:
                                        adj_mat[i, j] = 1
    return link_id, adj_mat


def run_section_2_sharp(
    beta, c_tup, M_tup, a_kp, th_mc, p_act_cap,
    mu2_cert, mu2_2nd_cert, mu1_cert,
    om1_ex, om2_ex_ratio, cm_BL,
    lam12_lt, lam1_lt, lam32_lt, sq4_map, u3_map,
    graph, tx, dfs_lib, link_id_map, adj_mat,
    M_EXACT=48, M_Q_END=140, exact_m_max=12, exact_indep_max=10,
    rigor_mode="cert-gpu",
):
    t0_s2 = time.time()
    c4, c3, c2 = c_tup
    M43, M33, M32, M22 = M_tup
    ea = math.exp(a_kp)
    nE = graph.nE
    u12 = float(iv(2, beta) / iv(1, beta))
    u1 = float(iv(3, beta) / iv(1, beta))
    u32 = float(iv(4, beta) / iv(1, beta))
    I1_b = float(iv(1, beta))
    lam_raw_arr = np.array([
        0.0, 0.0, 0.0,
        float(iv(2, 3 * beta) / iv(1, 3 * beta)),
        float(iv(2, 4 * beta) / iv(1, 4 * beta)),
        float(iv(2, 5 * beta) / iv(1, 5 * beta)),
    ], dtype=np.float64)

    lam12_lt_k7 = np.asarray(lam12_lt, dtype=np.float64)
    lam1_lt_k7 = np.asarray(lam1_lt, dtype=np.float64)
    lam32_lt_k7 = np.asarray(lam32_lt, dtype=np.float64)
    lam12_s_k7 = {
        3: float(max(lam12_lt_k7[4], lam12_lt_k7[5]) ** 2),
        4: float(max(lam12_lt_k7[2], lam12_lt_k7[3]) ** 2),
        5: float(max(lam12_lt_k7[0], lam12_lt_k7[1]) ** 2),
    }
    lam1_s_k7 = {
        3: float(max(lam1_lt_k7[4], lam1_lt_k7[5]) ** 2),
        4: float(max(lam1_lt_k7[2], lam1_lt_k7[3]) ** 2),
        5: float(max(lam1_lt_k7[0], lam1_lt_k7[1]) ** 2),
    }
    lam32_s_k7 = {
        3: float(max(lam32_lt_k7[4], lam32_lt_k7[5]) ** 2),
        4: float(max(lam32_lt_k7[2], lam32_lt_k7[3]) ** 2),
        5: float(max(lam32_lt_k7[0], lam32_lt_k7[1]) ** 2),
    }
    M_by_lt = np.array([1.0, 1.0, M22, M32, M33, M43], dtype=np.float64)
    lt_to_s = [5, 5, 4, 4, 3, 3]
    c_arr = np.array([0.0, 0.0, c2, c3, c4], dtype=np.float64)
    c_by_k = {4: c4, 3: c3, 2: c2, 1: 0.0}

    e_u = graph.e_u
    e_v = graph.e_v
    e_bd = graph.e_bd
    e_lt = graph.e_lt
    e_kv = graph.e_kv
    e_ku = graph.e_ku
    e_spl = graph.e_spl
    by_u = [[] for _ in range(256)]
    for ei in range(nE):
        by_u[int(e_u[ei])].append(ei)
    adj_top = [[] for _ in range(nE)]
    for ei in range(nE):
        ui = int(e_u[ei])
        vi = int(e_v[ei])
        bd1 = int(e_bd[ei])
        for ej in by_u[vi]:
            if int(e_v[ej]) == ui:
                continue
            adj_top[ei].append((ej, int(e_bd[ej]) != bd1))

    P1_4s = compute_P_4state(1, 4, alpha=8.0)
    P2_4s = compute_P_4state(2, 2, alpha=8.0)
    P1_t2 = compute_P_4state(2, 4, alpha=8.0)
    P1_t3 = compute_P_4state(3, 4, alpha=8.0)
    Plim_4 = [21.25 ** q for q in range(5)]

    assert 0.0 < th_mc <= 0.5
    thb = 1.0 - th_mc
    step_rat_t2_q = [P1_t3[q] / P1_t2[q] for q in range(5)]
    prev_P = P1_t2
    for t_chk in range(3, 51):
        cur_P = compute_P_4state(t_chk, 4, alpha=8.0)
        for q_chk in range(5):
            assert cur_P[q_chk] >= prev_P[q_chk] - 1e-12
            assert cur_P[q_chk] <= Plim_4[q_chk] + 1e-12
            assert cur_P[q_chk] / prev_P[q_chk] <= step_rat_t2_q[q_chk] + 1e-12
        prev_P = cur_P

    U_im = [1.0, 2.0]
    for _ in range(28):
        U_im.append(2.0 * U_im[-1] + U_im[-2])

    delta_even_lt = np.zeros(6, dtype=np.float64)
    for lt in range(6):
        s = lt_to_s[lt]
        val = sum(
            (d * d) * M_by_lt[lt] * ea * (float(iv(d, beta)) / I1_b)
            * ((float(iv(d, s * beta)) / float(iv(1, s * beta))) ** 0.5)
            for d in range(5, 26, 2)
        )
        t27 = (27 * 27) * M_by_lt[lt] * ea * (_bessel_upper(27, beta) / I1_b)
        assert t27 / (1.0 - 0.05) < 1e-12
        delta_even_lt[lt] = val + 1e-12

    w1_edge = M_by_lt[e_lt] * ea * u1 * lam1_lt_k7[e_lt]
    w_ear_step = w1_edge + delta_even_lt[e_lt]
    T1 = np.full(nE, 0.14, dtype=np.float64)
    sw1_by_e = c_arr[e_kv] * (3.0 ** (2.0 / 3.0)) * ea * u1 / 3.0
    for _ in range(60):
        fac = w_ear_step * (1.0 + math.sqrt(3.0) * T1 + 4.5 * T1 * T1)
        T1 = np.array([
            sum((fac[ej] * sw1_by_e[ei]) if is_sw else fac[ej] for ej, is_sw in adj_top[ei])
            for ei in range(nE)
        ])
    T1 = T1 * (1.0 + 1e-10) + 1e-12
    fac_chk = w_ear_step * (1.0 + math.sqrt(3.0) * T1 + 4.5 * T1 * T1)
    T1_chk = np.array([
        sum((fac_chk[ej] * sw1_by_e[ei]) if is_sw else fac_chk[ej] for ej, is_sw in adj_top[ei])
        for ei in range(nE)
    ])
    assert np.all(T1_chk <= T1), f"T1 post-fixed-point check failed: max={float(np.max(T1_chk - T1))}"

    w1_by_lt = {lt: float(np.max(w1_edge[e_lt == lt])) for lt in range(6)}
    ear_by_lt = {lt: float(np.max((w_ear_step * T1)[e_lt == lt])) for lt in range(6)}
    d0_by_lt = {lt: 1.0 + float(delta_even_lt[lt]) for lt in range(6)}

    ch_1 = {
        0: [], 1: [w1_by_lt[5]], 2: [w1_by_lt[3]] * 2,
        3: [w1_by_lt[1], w1_by_lt[3], w1_by_lt[3]], 4: [w1_by_lt[0]] * 3 + [w1_by_lt[1]],
    }
    ch_0 = {
        0: [], 1: [d0_by_lt[5]], 2: [d0_by_lt[3]] * 2,
        3: [d0_by_lt[1], d0_by_lt[3], d0_by_lt[3]], 4: [d0_by_lt[0]] * 3 + [d0_by_lt[1]],
    }
    er_1 = {
        0: [], 1: [ear_by_lt[5]], 2: [ear_by_lt[3]] * 2,
        3: [ear_by_lt[1], ear_by_lt[3], ear_by_lt[3]], 4: [ear_by_lt[0]] * 3 + [ear_by_lt[1]],
    }
    er_0 = {0: [], 1: [1.0], 2: [1.0] * 2, 3: [1.0] * 3, 4: [1.0] * 4}
    sw_1 = {
        4: [w1_by_lt[5]] * 2, 3: [w1_by_lt[3], w1_by_lt[3], w1_by_lt[4]],
        2: [w1_by_lt[1], w1_by_lt[3], w1_by_lt[3], w1_by_lt[2]],
    }
    sw_0 = {
        4: [d0_by_lt[5]] * 2, 3: [d0_by_lt[3], d0_by_lt[3], d0_by_lt[4]],
        2: [d0_by_lt[1], d0_by_lt[3], d0_by_lt[3], d0_by_lt[2]],
    }

    all_slot_cfgs = [
        (ch_1[d_][:r] + er_1[d_][r:], ch_0[d_][:r] + er_0[d_][r:])
        for d_ in (1, 2, 3, 4) for r in range(d_ + 1)
    ] + [(sw_1[k], sw_0[k]) for k in (2, 3, 4)]
    c_step_t2_thb = [step_rat_t2_q[q] ** thb for q in range(5)]
    R_s1_all = 1.0
    R_inf_box = 1.0
    for s1_cfg, s0_cfg in all_slot_cfgs:
        n_c = len(s1_cfg)
        W_q = [0.0] * (n_c + 1)
        for mask in range(1 << n_c):
            qc = mask.bit_count()
            pw = 1.0
            for i_c in range(n_c):
                pw *= s1_cfg[i_c] if ((mask >> i_c) & 1) else s0_cfg[i_c]
            W_q[qc] += pw
        den_t1 = sum(W_q[q] * (om1_ex[q] ** th_mc) * (P1_4s[q] ** thb) for q in range(n_c + 1))
        num_t1 = sum(W_q[q] * (om1_ex[q] ** th_mc) * (P1_t2[q] ** thb) for q in range(n_c + 1))
        R_t1_cfg = (num_t1 / den_t1) + 1e-12
        amax = [W_q[q] * (om1_ex[q] ** th_mc) * (Plim_4[q] ** thb) for q in range(n_c + 1)]
        lo_b, hi_b = 1.0, max(c_step_t2_thb[:n_c + 1])
        for _ in range(60):
            mid_b = 0.5 * (lo_b + hi_b)
            lhs_b = sum(amax[q] * max(0.0, c_step_t2_thb[q] - mid_b) for q in range(1, n_c + 1))
            if lhs_b <= (mid_b - 1.0) * W_q[0]:
                hi_b = mid_b
            else:
                lo_b = mid_b
        hi_b += 1e-12
        assert sum(amax[q] * max(0.0, c_step_t2_thb[q] - hi_b) for q in range(1, n_c + 1)) <= (hi_b - 1.0) * W_q[0]
        R_s1_all = max(R_s1_all, R_t1_cfg, hi_b)
        num_inf = sum(W_q[q] * (om1_ex[q] ** th_mc) * (Plim_4[q] ** thb) for q in range(n_c + 1))
        R_inf_box = max(R_inf_box, (num_inf / den_t1) + 1e-12)
    r_s1_P = R_s1_all ** (1.0 / thb)
    r_inf_P = R_inf_box ** (1.0 / thb)

    r11s, rwts = [], []
    for lt in range(6):
        s = lt_to_s[lt]
        w2 = u12 * lam12_lt_k7[lt]
        r11 = rwt = 0.0
        for k in range(2, 14):
            d_ = 2 * k
            u_d = float(iv(d_, beta) / I1_b)
            lsq = float(lam32_lt_k7[lt]) if d_ == 4 else float((iv(d_, s * beta) / iv(1, s * beta)) ** 0.5)
            # Universal sharp C_om: 2*sqrt(2) at k=2, 503/100 at k=3, 19*k^2 for k >= 4
            C_om = math.sqrt(8.0) if k == 2 else (5.03 if k == 3 else 19.0 * float(k * k))
            C_P = (k / 2.0) * (4.0 + 8.0 * r_s1_P) if k == 2 else (k / 2.0) * U_im[2 * k - 1] * r_inf_P
            term = (u_d * lsq / w2) * (C_om ** th_mc) * (C_P ** thb)
            r11 += term
            rwt += k * term
        u28_ub = _bessel_upper(28, beta) / I1_b
        ch28_ub = ((19.0 * 14.0 * 14.0) ** th_mc) * ((7.0 * ((1.0 + math.sqrt(2.0)) ** 28) * r_inf_P) ** thb)
        t28_ub = (u28_ub / w2) * ch28_ub
        assert 14.0 * t28_ub / (1.0 - 0.05) < 1e-12
        r11s.append(r11 + 1e-12)
        rwts.append(rwt + 1e-12)

    r_max = max(r11s)
    rwt_max = max(rwts)
    disc = math.sqrt((1.0 - r_max) ** 2 + 4.0 * (p_act_cap ** 2) * r_max)
    lam_2ch = 0.5 * ((1.0 + r_max) + disc)
    lam_2ch_lo = 0.5 * ((1.0 + r_max) - disc)
    c_phi = p_act_cap * math.sqrt(r_max)
    s_phi = lam_2ch - 1.0
    nrm_phi = math.hypot(c_phi, s_phi)
    c_phi /= nrm_phi
    s_phi /= nrm_phi
    kap = rwt_max / r_max
    Dpp = c_phi * c_phi + kap * s_phi * s_phi
    Dmm = s_phi * s_phi + kap * c_phi * c_phi
    Dpm = (kap - 1.0) * s_phi * c_phi
    eta_2ch = lam_2ch_lo / lam_2ch
    root_odd_fac = Dpp * Dpp + 2.0 * Dpm * Dpm * eta_2ch + Dmm * Dmm * (eta_2ch ** 4)
    w_e_base = M_by_lt[e_lt] * ea * u12 * lam12_lt_k7[e_lt] * lam_2ch

    def make_ch(csq):
        Fch_by_k = {
            kv: [
                eval_F_slots_exact(
                    ch_1[5 - kv][:min(r, 5 - kv)] + er_1[5 - kv][min(r, 5 - kv):],
                    ch_0[5 - kv][:min(r, 5 - kv)] + er_0[5 - kv][min(r, 5 - kv):],
                    csq,
                )
                for r in range(5)
            ]
            for kv in (1, 2, 3, 4)
        }
        g_t = {
            d: [math.log(eval_F_slots_exact(ch_1[d][:r] + er_1[d][r:], ch_0[d][:r] + er_0[d][r:], csq)) for r in range(d + 1)]
            for d in (1, 2, 3, 4)
        }
        rat = [0.0] * 65
        for N in range(1, 65):
            remD = 2 * cm_BL[N]
            remV = N
            tot = 0.0
            for d, cap in ((4, 8), (3, 24), (2, 24), (1, 8)):
                cnt = min(cap, remV)
                if cnt == 0:
                    continue
                remV -= cnt
                fc = min(cnt, remD // d)
                tot += fc * g_t[d][d]
                remD -= fc * d
                ld = cnt - fc
                if ld > 0:
                    if remD > 0:
                        tot += g_t[d][remD]
                        remD = 0
                        ld -= 1
                    tot += ld * g_t[d][0]
            rat[N] = tot / N
        asymp = math.exp(max(rat[1:]))

        def fm(m):
            return math.exp(max(rat[1:min(m, 64) + 1]) * m)

        swm = {k: eval_F_slots_exact(sw_1[k], sw_0[k], csq) for k in (2, 3, 4)}
        return Fch_by_k, asymp, fm, swm

    csq1_mc = [(om1_ex[q] ** th_mc) * (P1_4s[q] ** thb) for q in range(5)]
    csq2_mc = [(om2_ex_ratio[q] ** th_mc) * (P2_4s[q] ** thb) for q in range(3)]
    att_pen = (math.sqrt(2.0)) ** th_mc
    att_pen_23 = (math.sqrt(10.0) / 2.0) ** th_mc
    Fch_s, asymp_s, f_ch_s, sw_m_s = make_ch(om1_ex)
    Fch_m, asymp_m, f_ch_m, sw_m_m = make_ch(csq1_mc)
    upg_k1 = max(
        eval_F_slots_exact([w1_by_lt[0]] * q, [d0_by_lt[0]] * q, csq2_mc)
        / eval_F_slots_exact([w1_by_lt[0]] * q, [d0_by_lt[0]] * q, csq1_mc)
        for q in (0, 1, 2)
    )
    upg_k2 = max(
        eval_F_slots_exact([w1_by_lt[1]] * q, [d0_by_lt[1]] * q, csq2_mc)
        / eval_F_slots_exact([w1_by_lt[1]] * q, [d0_by_lt[1]] * q, csq1_mc)
        for q in (0, 1)
    )
    upg_map = {4: 1.0, 3: 1.0, 2: upg_k2, 1: upg_k1}

    w_f_chk = {
        1: [lam12_lt_k7[0] * lam_2ch] * 3 + [lam12_lt_k7[1] * lam_2ch] * 3,
        2: [
            lam12_lt_k7[1] * lam_2ch,
            M22 * lam12_lt_k7[2] * lam_2ch, M22 * lam12_lt_k7[2] * lam_2ch,
            M32 * lam12_lt_k7[3] * lam_2ch, M32 * lam12_lt_k7[3] * lam_2ch,
        ],
        3: [
            M32 * lam12_lt_k7[3] * lam_2ch, M32 * lam12_lt_k7[3] * lam_2ch,
            M33 * lam12_lt_k7[4] * lam_2ch, M43 * lam12_lt_k7[5] * lam_2ch,
        ],
        4: [M43 * lam12_lt_k7[5] * lam_2ch] * 3,
    }
    vis = {}
    for k_v in (1, 2, 3, 4):
        ws = w_f_chk[k_v]
        sf = (c_by_k[k_v] * (2.0 ** (2.0 / 3.0)) * ea * u12 / 2.0 * sw_m_m.get(k_v, 1.0)) * (k_v - 1) * sum(ws)
        wr = max(
            ((sum(ws) - ws[i] - ws[j1] - ws[j2]) + sf) / ((sum(ws) - ws[i]) + sf)
            for i in range(len(ws))
            for j1 in range(len(ws))
            for j2 in range(j1 + 1, len(ws))
            if j1 != i and j2 != i
        )
        vis[k_v] = (wr * (4.0 ** th_mc) * upg_map[k_v]) / asymp_m
    vis_t3 = (0.200 * (4.0 ** th_mc)) / asymp_m
    max_vis = max(vis.values())
    assert max_vis < 1.0 and vis_t3 < 1.0
    print(f"  [2C] sharp all-spin (th={th_mc:.3f}): lam_2ch={lam_2ch:.5f}, root_odd={root_odd_fac:.5f}, "
          f"asymp_m={asymp_m:.5f}, max_vis={max_vis:.5f}", flush=True)

    g_nosw = np.ones((5, 5, 5), dtype=np.float64)
    g_sw = np.ones((5, 5, 5), dtype=np.float64)
    for ka in range(1, 5):
        for kb in range(ka, 5):
            g_nosw[1, ka, kb] = g_nosw[1, kb, ka] = 1.0 + mu2_cert[1, ka, kb] + mu2_2nd_cert[ka, kb]
            for kv in (2, 3, 4):
                g_nosw[kv, ka, kb] = g_nosw[kv, kb, ka] = math.exp(mu2_cert[kv, ka, kb])
    for kv in (2, 3, 4):
        for ku in range(1, 5):
            for kw in range(1, 5):
                g_sw[kv, ku, kw] = math.exp(mu1_cert[kv, ku] + mu1_cert[kv, kw])

    max_p_act = 0.0
    for kv in (1, 2, 3, 4):
        f_max = Fch_m[kv][5 - kv] * float(np.max(g_nosw[kv]))
        max_p_act = max(max_p_act, (f_max - 1.0) / f_max)
        if kv >= 2:
            fs_max = sw_m_m[kv] * float(np.max(g_sw[kv]))
            max_p_act = max(max_p_act, (fs_max - 1.0) / fs_max)
    assert max_p_act <= p_act_cap

    ec_kv = e_kv[graph.uniq_last_e]
    q7_ku = e_ku[graph.q_se7]
    q7_kv = e_kv[graph.q_se7]
    q7_kw = ec_kv[graph.last_e_orb7_ecidx[graph.q_cols7]]
    q7_ka = np.minimum(q7_ku, q7_kw)
    q7_kb = np.maximum(q7_ku, q7_kw)

    l1_ku = e_ku[graph.lift_e4]
    l1_kv = e_kv[graph.lift_e4]
    l1_kw = e_kv[graph.lift_e5]
    l1_ka = np.minimum(l1_ku, l1_kw)
    l1_kb = np.maximum(l1_ku, l1_kw)
    l2_ku = e_ku[graph.lift_e5]
    l2_kv = e_kv[graph.lift_e5]
    l2_kw = ec_kv[graph.last_e_orb7_ecidx]
    l2_ka = np.minimum(l2_ku, l2_kw)
    l2_kb = np.maximum(l2_ku, l2_kw)

    sw_m_arr = np.array([1.0, 1.0, sw_m_m[2], sw_m_m[3], sw_m_m[4]], dtype=np.float64)
    sw_s_arr = np.array([1.0, 1.0, sw_m_s[2], sw_m_s[3], sw_m_s[4]], dtype=np.float64)
    sw_base = c_arr[e_kv] * (2.0 ** (2.0 / 3.0)) * ea * u12 / 2.0 * sw_m_arr[e_kv]
    sw_base0 = c_arr[e_kv] * (2.0 ** (2.0 / 3.0)) * ea * u12 / 2.0 * sw_s_arr[e_kv]
    q_dat_m = np.where(
        graph.q_sw7 != 0,
        w_e_base[graph.q_se7] * sw_base[graph.q_se7] * g_sw[q7_kv, q7_ku, q7_kw],
        w_e_base[graph.q_se7] * g_nosw[q7_kv, q7_ka, q7_kb],
    )
    q_dat_u = np.where(
        graph.q_sw7 != 0,
        w_e_base[graph.q_se7] * sw_base0[graph.q_se7],
        w_e_base[graph.q_se7],
    )
    assert float(np.min(q_dat_m - q_dat_u)) >= -1e-14

    t_cw = time.time()
    M7_sccT = csr_matrix(
        (q_dat_m[graph.edge_ok7 != 0], (graph.c_scc7, graph.r_scc7)),
        shape=(graph.n_scc7, graph.n_scc7),
    ).tocsr()
    rho_rig, u_cert7 = ymcore.collatz_wielandt(
        M7_sccT.indptr, M7_sccT.indices, M7_sccT.data,
        warmup_iters=45, max_iters=25, tol=1e-5, certified_upward=True,
    )
    rho_tail = rho_rig * asymp_m
    del M7_sccT
    assert rho_tail < 0.995
    print(f"  [2E] ymcore FE_UPWARD Collatz-Wielandt: rho={rho_rig:.5f}, rho_tail={rho_tail:.5f} ({time.time()-t_cw:.2f}s)", flush=True)

    u_full7 = np.zeros(graph.n_orb7, dtype=np.float64)
    u_full7[graph.scc_idx7] = u_cert7
    in_scc_mask = graph.in_scc7 != 0
    if np.any(~in_scc_mask):
        M7_allT = csr_matrix((q_dat_m, (graph.q_cols7, graph.q_rows7)), shape=(graph.n_orb7, graph.n_orb7)).tocsr()
        for _ in range(15):
            u_full7[~in_scc_mask] = (M7_allT @ u_full7)[~in_scc_mask] / rho_rig
        mu_chk = M7_allT @ u_full7
        nz_u = u_full7 > 0.0
        if np.any(~nz_u):
            assert float(np.max(mu_chk[~nz_u])) == 0.0
        assert float(np.max(mu_chk[nz_u] / u_full7[nz_u])) <= rho_rig + 1e-10
        del M7_allT
    u_orb_sums7 = graph.e_stab_sz * np.bincount(graph.last_e_orb7_ecidx, weights=u_full7, minlength=9)

    t_prop = time.time()
    wl1_u = np.where(graph.lift_sw1 != 0, w_e_base[graph.lift_e4] * sw_base0[graph.lift_e4], w_e_base[graph.lift_e4])
    wl2_u = np.where(graph.lift_sw2 != 0, w_e_base[graph.lift_e5] * sw_base0[graph.lift_e5], w_e_base[graph.lift_e5])
    ex_u_lo, U0_lo, U1_lo, _, w_lo = tx.propagate_192(
        M_EXACT, -1, rigor_mode, q_dat_u, graph.lift_srat * wl1_u * wl2_u, w_e_base, sw_base0, None, None,
    )
    u_tail_by_m, _, _ = tx.propagate_tail_f64(M_EXACT, M_Q_END, -1, q_dat_u, U0_lo, U1_lo)

    wl1_m = np.where(
        graph.lift_sw1 != 0,
        w_e_base[graph.lift_e4] * sw_base[graph.lift_e4] * g_sw[l1_kv, l1_ku, l1_kw],
        w_e_base[graph.lift_e4] * g_nosw[l1_kv, l1_ka, l1_kb],
    )
    wl2_m = np.where(
        graph.lift_sw2 != 0,
        w_e_base[graph.lift_e5] * sw_base[graph.lift_e5] * g_sw[l2_kv, l2_ku, l2_kw],
        w_e_base[graph.lift_e5] * g_nosw[l2_kv, l2_ka, l2_kb],
    )
    ex_v_hi, V0_hi, V1_hi, v_mix, w_hi = tx.propagate_192(
        M_EXACT, +1, rigor_mode, q_dat_m, graph.lift_srat * wl1_m * wl2_m, w_e_base, sw_base, g_nosw, g_sw,
    )
    v_tail_by_m, V0_end, V1_end = tx.propagate_tail_f64(M_EXACT, M_Q_END, +1, q_dat_m, V0_hi, V1_hi)
    dt_prop = time.time() - t_prop

    for mc in range(exact_m_max + 2, M_EXACT + 1, 2):
        assert float(np.min(ex_v_hi[mc] - ex_u_lo[mc])) >= 0.0

    tail_split = np.zeros((9, 9, 2), dtype=np.float64)
    tail_nr = np.zeros((9, 9, 2), dtype=np.float64)
    for mc in range(M_EXACT + 2, M_Q_END + 1, 2):
        v0, v1 = v_tail_by_m[mc]
        u0, u1_ = u_tail_by_m[mc]
        assert float(np.min(v0 - u0)) >= 0.0 and float(np.min(v1 - u1_)) >= 0.0
        fm = f_ch_m(mc)
        fms = f_ch_s(mc)
        fnr = f_ch_m(mc - 1)
        tail_split[:, :, 0] += v0 * fm - u0 * (fm - fms)
        tail_split[:, :, 1] += v1 * fm - u1_ * (fm - fms)
        tail_nr[:, :, 0] += v0 * fnr
        tail_nr[:, :, 1] += v1 * fnr

    n_rem_even = max(0, (512 - M_Q_END) // 2)
    geom_fin = (rho_tail ** 2) * (1.0 - (rho_tail ** (2 * n_rem_even))) / (1.0 - rho_tail ** 2) if n_rem_even > 0 else 0.0
    nz_u = u_full7 > 0.0
    if np.any(~nz_u):
        assert float(np.max(V0_end[~nz_u])) == 0.0 and float(np.max(V1_end[~nz_u])) == 0.0
    alphas = np.maximum(
        np.max(V0_end[nz_u] / u_full7[nz_u, None], axis=0),
        np.max(V1_end[nz_u] / u_full7[nz_u, None], axis=0),
    )
    cw_full = alphas[:, None] * u_orb_sums7[None, :] * f_ch_m(M_Q_END) * geom_fin
    cw_nr = alphas[:, None] * u_orb_sums7[None, :] * f_ch_m(M_Q_END - 1) * geom_fin
    tail_split[:, :, 0] += cw_full
    tail_split[:, :, 1] += cw_full
    tail_nr[:, :, 0] += cw_nr
    tail_nr[:, :, 1] += cw_nr
    print(f"  [2F] ymcore ({tx.active_backend}/{rigor_mode}) M_EXACT={M_EXACT} + tail in {dt_prop:.2f}s "
          f"(v_mix=[{min(v_mix):.4f},{max(v_mix):.4f}], cw_max={float(np.max(cw_full)):.2e})", flush=True)

    t_2g = time.time()
    bn_map = {}
    bnu_list = []
    bnv_list = []
    lid_list = []
    for i in range(nE):
        ui = int(e_u[i])
        vi = int(e_v[i])
        bdi = int(e_bd[i])
        ku_key = (ui, bdi)
        kv_key = (vi, bdi)
        if ku_key not in bn_map:
            bn_map[ku_key] = len(bn_map)
        if kv_key not in bn_map:
            bn_map[kv_key] = len(bn_map)
        bnu_list.append(bn_map[ku_key])
        bnv_list.append(bn_map[kv_key])
        lid_list.append(link_id_map[(ui, vi)])
    assert len(bn_map) <= 512

    u_vi_a = e_u.astype(np.int32)
    v_vi_a = e_v.astype(np.int32)
    bd_a = e_bd.astype(np.int32)
    sp_a = e_spl.astype(np.int32)
    lid_a = np.array(lid_list, dtype=np.int32)
    ku_a = e_ku.astype(np.int32)
    kv_a = e_kv.astype(np.int32)
    bnu_a = np.array(bnu_list, dtype=np.int32)
    bnv_a = np.array(bnv_list, dtype=np.int32)
    we_a = (M_by_lt[e_lt] * ea * u12 * lam_2ch * (1.0 + 1e-13)).astype(np.float64)
    we_lo_a = (M_by_lt[e_lt] * ea * u12 * lam_2ch * (1.0 - 1e-13)).astype(np.float64)

    tr_off = [0]
    tr_dst = []
    tr_step = []
    tr_step0_lo = []
    for i in range(nE):
        ku = int(ku_a[i])
        kv = int(kv_a[i])
        sw = c_by_k[kv] * (2.0 ** (2.0 / 3.0)) * ea * u12 / 2.0
        for j, is_sw in adj_top[i]:
            kw = int(kv_a[j])
            tr_dst.append(j)
            tw = (g_sw[kv, ku, kw] * sw if is_sw else g_nosw[kv, ku, kw]) * (1.0 + 1e-13)
            tw0 = (sw if is_sw else 1.0) * (1.0 - 1e-13)
            tr_step.append(tw * we_a[j] * (1.0 + 1e-14))
            tr_step0_lo.append(tw0 * we_lo_a[j] * (1.0 - 1e-14))
        tr_off.append(len(tr_dst))
    tro_a = np.array(tr_off, dtype=np.int32)
    trd_a = np.array(tr_dst, dtype=np.int32)
    trs_a = np.array(tr_step, dtype=np.float64)
    trs0_a = np.array(tr_step0_lo, dtype=np.float64)

    G = Graph50C()
    G.n_states = nE
    G.u_vi = u_vi_a.ctypes.data_as(ctypes.POINTER(ctypes.c_int))
    G.v_vi = v_vi_a.ctypes.data_as(ctypes.POINTER(ctypes.c_int))
    G.bd = bd_a.ctypes.data_as(ctypes.POINTER(ctypes.c_int))
    G.sp = sp_a.ctypes.data_as(ctypes.POINTER(ctypes.c_int))
    G.lid = lid_a.ctypes.data_as(ctypes.POINTER(ctypes.c_int))
    G.ku = ku_a.ctypes.data_as(ctypes.POINTER(ctypes.c_int))
    G.kv = kv_a.ctypes.data_as(ctypes.POINTER(ctypes.c_int))
    G.bn_u = bnu_a.ctypes.data_as(ctypes.POINTER(ctypes.c_int))
    G.bn_v = bnv_a.ctypes.data_as(ctypes.POINTER(ctypes.c_int))
    G.w_edge = we_a.ctypes.data_as(ctypes.POINTER(ctypes.c_double))
    G.w_edge_lo = we_lo_a.ctypes.data_as(ctypes.POINTER(ctypes.c_double))
    G.tr_off = tro_a.ctypes.data_as(ctypes.POINTER(ctypes.c_int))
    G.tr_dst = trd_a.ctypes.data_as(ctypes.POINTER(ctypes.c_int))
    G.tr_step = trs_a.ctypes.data_as(ctypes.POINTER(ctypes.c_double))
    G.tr_step0_lo = trs0_a.ctypes.data_as(ctypes.POINTER(ctypes.c_double))
    G.n_links = adj_mat.shape[0]
    G.adj_q_mat = adj_mat.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8))
    for s in (3, 4, 5):
        G.lam_raw[s] = lam_raw_arr[s] * (1.0 + 1e-13)
        G.lam12_s[s] = lam12_s_k7[s] * (1.0 + 1e-13)
    for (s1, s2, s3), val in u3_map.items():
        G.u3_c[s1][s2][s3] = val * (1.0 + 1e-13)
    for kv in (1, 2, 3, 4):
        for r in range(5):
            G.Fch_m[kv][r] = Fch_m[kv][r] * (1.0 + 1e-13)
            G.Fch_m_lo[kv][r] = Fch_m[kv][r] * (1.0 - 1e-13)
            G.Fch_s[kv][r] = Fch_s[kv][r] * (1.0 + 1e-13)
    for kv in (2, 3, 4):
        G.sw_m[kv] = sw_m_m[kv] * (1.0 + 1e-13)
        G.sw_m_lo[kv] = sw_m_m[kv] * (1.0 - 1e-13)
        G.sw_s[kv] = sw_m_s[kv] * (1.0 + 1e-13)
    coords = [((vi >> 6) & 3, (vi >> 4) & 3, (vi >> 2) & 3, vi & 3) for vi in range(256)]
    for i in range(256):
        ci = coords[i]
        for j in range(256):
            cj = coords[j]
            G.dist_tab[i][j] = abs(ci[0] - cj[0]) + abs(ci[1] - cj[1]) + abs(ci[2] - cj[2]) + abs(ci[3] - cj[3])

    cl1_lookup = {(int(e_bd[i]), int(e_u[i]), int(e_v[i])): i for i in range(nE)}
    e_canon_rep_val = np.min(graph.G_e, axis=0)
    e_canon_g0 = np.array([int(np.flatnonzero(graph.G_e[:, e] == e_canon_rep_val[e])[0]) for e in range(nE)], dtype=np.int32)

    def simple_mat(dval, u_j, lam_d):
        m_ = lil_matrix((nE, nE), dtype=np.float64)
        for i in range(nE):
            ku = int(e_ku[i])
            kv = int(e_kv[i])
            wi = M_by_lt[e_lt[i]] * ea * u_j * (lam_d[int(e_spl[i])] ** 0.5)
            sw = c_arr[kv] * (dval ** (2.0 / 3.0)) * ea * u_j / float(dval) * sw_m_arr[kv]
            for j, is_sw in adj_top[i]:
                kw = int(e_kv[j])
                m_[i, j] = (wi * sw * g_sw[kv, ku, kw]) if is_sw else (wi * g_nosw[kv, ku, kw])
        return m_.tocsr()

    mat1 = simple_mat(3, u1, lam1_s_k7)
    mat32 = simple_mat(4, u32, lam32_s_k7)

    def cw_tail_small(mat, E0, sids_A, in_bB, u_j, lam_d, f_ch_fn, m_max):
        n = mat.shape[0]
        u = np.ones(n, dtype=np.float64)
        for _ in range(40):
            nu = mat.T @ u
            mx = float(np.max(nu))
            if mx == 0.0:
                break
            u = nu / mx
        u = np.maximum(u, 1e-12)
        rho_m = float(np.max((mat.T @ u) / u)) + 1e-12
        rt_m = rho_m * (f_ch_fn(64) ** (1.0 / 64.0))
        assert rt_m < 0.95
        degA = E0.shape[1]
        sp = 0.0
        cl = 0.0
        cur = E0.copy()
        for m in range(1, m_max + 1):
            cur = mat.T @ cur
            if m >= 4 and m % 2 == 0:
                sp += (sum(cur[sids_A[col], col] for col in range(degA)) / 2.0) * f_ch_fn(m)
            if in_bB and m >= 3 and m % 2 == 1:
                for col in range(degA):
                    un = int(e_v[sids_A[col]])
                    for j in in_bB:
                        if int(e_u[j]) == un:
                            continue
                        cl += cur[j, col] * (M_by_lt[e_lt[j]] * ea * u_j * (lam_d[int(e_spl[j])] ** 0.5)) * f_ch_fn(m + 1)
        alpha_c = np.max(cur / u[:, None], axis=0)
        sp_tail = 0.5 * sum(alpha_c[col] * u[sids_A[col]] for col in range(degA)) * f_ch_fn(m_max) * (rt_m ** 2) / (1.0 - rt_m ** 2)
        cl_tail = 0.0
        if in_bB:
            max_w = max(M_by_lt[e_lt[j]] * ea * u_j * (lam_d[int(e_spl[j])] ** 0.5) for j in in_bB)
            cl_tail = float(np.sum(alpha_c)) * sum(u[j] for j in in_bB) * max_w * f_ch_fn(m_max + 1) * (rt_m / (1.0 - rt_m ** 2))
        return sp + sp_tail, cl + cl_tail

    pure_ge5 = 0.0
    max_g_all = max(float(np.max(g_nosw)), float(np.max(g_sw)))
    for d_ in range(5, 25):
        rd = 6.0 * max(M_tup) * ea * float(iv(d_, beta) / I1_b) * float((iv(d_, 5 * beta) / iv(1, 5 * beta)) ** 0.5) * asymp_m * max_g_all
        assert rd < 0.35
        pure_ge5 += (d_ * d_) * (rd ** 4) / (1.0 - rd * rd)
    r25_ub = 6.0 * max(M_tup) * ea * (_bessel_upper(25, beta) / I1_b) * asymp_m * max_g_all
    assert (25 * 25) * (r25_ub ** 4) / (1.0 - 0.05) < 1e-12
    pure_ge5 += 1e-12

    def exact_ch_py(Fch_tab, sw_tab, verts, bds, kvs):
        m = len(verts)
        ce = set()
        for i in range(m):
            a, b = verts[i], verts[(i + 1) % m]
            ce.add((a, b))
            ce.add((b, a))
        vb = [set() for _ in range(m)]
        for i in range(m):
            vb[i].add(bds[i])
            vb[(i + 1) % m].add(bds[i])
        dc = [0] * m
        for i in range(m):
            for j in range(i + 1, m):
                if (verts[i], verts[j]) in ce:
                    continue
                if G.dist_tab[verts[i]][verts[j]] == 1 and (vb[i] & vb[j]):
                    dc[i] += 1
                    dc[j] += 1
        pa = pnr = 1.0
        for idx in range(m):
            is_sw = bds[(idx - 1) % m] != bds[idx]
            vf = sw_tab[kvs[idx]] if (is_sw and kvs[idx] >= 2) else Fch_tab[kvs[idx]][min(dc[idx], 4)]
            pa *= vf
            if idx > 0:
                pnr *= vf
        return pa, pnr

    mu2_req = np.zeros((5, 5, 5), dtype=np.float64)
    mu2_2nd_req = np.zeros((5, 5), dtype=np.float64)
    mu1_req = np.zeros((5, 5), dtype=np.float64)
    E_out = {}
    cl_out = {}
    n_threads = min(10, max(1, os.cpu_count() or 4))

    def v2i(v):
        return ((v[0] * 4 + v[1]) * 4 + v[2]) * 4 + v[3]

    total_dfs_hits = 0
    for vn, vpt, kv0 in (("k4", (0, 0, 0, 0), 4), ("k3", (1, 0, 0, 0), 3),
                         ("k2", (1, 1, 0, 0), 2), ("k1", (1, 1, 1, 0), 1)):
        vi = v2i(vpt)
        sids = by_u[vi]
        bds_v = sorted(set(int(e_bd[s]) for s in sids))
        bA_id = bds_v[0]
        bB_id = bds_v[1] if kv0 >= 2 else -1
        e0_A = [s for s in sids if int(e_bd[s]) == bA_id]
        degA = len(e0_A)
        n2i = {int(e_v[s]): idx for idx, s in enumerate(e0_A)}
        nk = [int(e_kv[s]) for s in e0_A]
        Sf = np.zeros((degA, degA), dtype=np.float64)
        Snr = np.zeros((degA, degA), dtype=np.float64)
        cle = np.zeros(degA, dtype=np.float64)
        clnre = np.zeros(degA, dtype=np.float64)

        for i0, s0 in enumerate(e0_A):
            v1 = int(e_v[s0])
            bd0 = int(e_bd[s0])
            sp0 = int(e_spl[s0])
            w0 = we_a[s0]
            w0_lo = we_lo_a[s0]
            k1 = int(e_kv[s0])
            for p1 in range(tro_a[s0], tro_a[s0 + 1]):
                s1 = int(trd_a[p1])
                v2 = int(e_v[s1])
                bd1 = int(e_bd[s1])
                sp1_ = int(e_spl[s1])
                k2 = int(e_kv[s1])
                w1 = w0 * trs_a[p1]
                w1_0 = w0_lo * trs0_a[p1]
                for p2 in range(tro_a[s1], tro_a[s1 + 1]):
                    s2 = int(trd_a[p2])
                    v3 = int(e_v[s2])
                    bd2 = int(e_bd[s2])
                    sp2 = int(e_spl[s2])
                    k3 = int(e_kv[s2])
                    w2 = w1 * trs_a[p2]
                    w2_0 = w1_0 * trs0_a[p2]
                    for p3 in range(tro_a[s2], tro_a[s2 + 1]):
                        s3 = int(trd_a[p3])
                        if int(e_v[s3]) != vi or v3 == v1:
                            continue
                        bd3 = int(e_bd[s3])
                        sp3 = int(e_spl[s3])
                        w3 = w2 * trs_a[p3]
                        w3_0 = w2_0 * trs0_a[p3]
                        sq = sq4_map[tuple(sorted((sp0, sp1_, sp2, sp3)))]
                        cm_a, cm_n = exact_ch_py(Fch_m, sw_m_m, (vi, v1, v2, v3), (bd0, bd1, bd2, bd3), (kv0, k1, k2, k3))
                        cs_a, _ = exact_ch_py(Fch_s, sw_m_s, (vi, v1, v2, v3), (bd0, bd1, bd2, bd3), (kv0, k1, k2, k3))
                        ta = (w3 * cm_a - w3_0 * (cm_a - cs_a)) * sq * (1.0 + 1e-12)
                        tn = w3 * cm_n * sq * (1.0 + 1e-12)
                        if bd3 == bA_id:
                            Sf[i0, n2i[v3]] += 0.5 * ta
                            Snr[i0, n2i[v3]] += 0.5 * tn
                        if bB_id >= 0 and bd3 == bB_id:
                            cle[i0] += ta
                            clnre[i0] += tn

        sids_A_i32 = np.array(e0_A, dtype=np.int32)
        err_c = ctypes.c_int(0)
        for m_tgt in range(6, exact_m_max + 1, 2):
            hits = dfs_lib.run_exact_m_dfs_pool(
                ctypes.byref(G), vi, kv0, bA_id, bB_id, degA,
                sids_A_i32.ctypes.data_as(ctypes.POINTER(ctypes.c_int)), m_tgt,
                1 if m_tgt <= exact_indep_max else 0, n_threads,
                Sf.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                Snr.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                cle.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                clnre.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                ctypes.byref(err_c),
            )
            assert err_c.value == 0, "worker thread directed rounding self-test failed"
            total_dfs_hits += int(hits)

        in_A_es = [cl1_lookup[(bA_id, int(e_v[e0_A[j]]), vi)] for j in range(degA)]
        in_B_es = [(int(e_u[ej]), ej) for ej in range(nE) if bB_id >= 0 and int(e_v[ej]) == vi and int(e_bd[ej]) == bB_id]
        for col in range(degA):
            e0 = e0_A[col]
            ec_i = int(graph.e_orb_idx[e0])
            gc_ = int(e_canon_g0[e0])
            w1_ = int(e_v[e0])
            for jc in range(degA):
                if jc == col:
                    continue
                ej = in_A_es[jc]
                ej_c = int(graph.G_e[gc_, ej])
                wj = float(w_e_base[ej])
                af = sum(
                    (ex_v_hi[mc][ec_i, ej_c] * f_ch_m(mc) - ex_u_lo[mc][ec_i, ej_c] * (f_ch_m(mc) - f_ch_s(mc))) * wj
                    for mc in range(exact_m_max + 2, M_EXACT + 1, 2)
                ) + tail_split[ec_i, int(graph.e_orb_idx[ej_c]), int(graph.e_req_par[ej_c])] * wj
                an = sum(
                    ex_v_hi[mc][ec_i, ej_c] * f_ch_m(mc - 1) * wj
                    for mc in range(exact_m_max + 2, M_EXACT + 1, 2)
                ) + tail_nr[ec_i, int(graph.e_orb_idx[ej_c]), int(graph.e_req_par[ej_c])] * wj
                Sf[col, jc] += 0.5 * af
                Snr[col, jc] += 0.5 * an
            if bB_id >= 0:
                for uj, ej in in_B_es:
                    if uj == w1_:
                        continue
                    ej_c = int(graph.G_e[gc_, ej])
                    wj = float(w_e_base[ej])
                    af = sum(
                        (ex_v_hi[mc][ec_i, ej_c] * f_ch_m(mc) - ex_u_lo[mc][ec_i, ej_c] * (f_ch_m(mc) - f_ch_s(mc))) * wj
                        for mc in range(exact_m_max + 2, M_EXACT + 1, 2)
                    ) + tail_split[ec_i, int(graph.e_orb_idx[ej_c]), int(graph.e_req_par[ej_c])] * wj
                    an = sum(
                        ex_v_hi[mc][ec_i, ej_c] * f_ch_m(mc - 1) * wj
                        for mc in range(exact_m_max + 2, M_EXACT + 1, 2)
                    ) + tail_nr[ec_i, int(graph.e_orb_idx[ej_c]), int(graph.e_req_par[ej_c])] * wj
                    cle[col] += af
                    clnre[col] += an

        E0 = np.zeros((nE, degA), dtype=np.float64)
        for col, sid in enumerate(e0_A):
            E0[sid, col] = 1.0
        in_bB = [j for j in range(nE) if bB_id >= 0 and int(e_v[j]) == vi and int(e_bd[j]) == bB_id]
        sp1, cl1 = cw_tail_small(mat1, E0, e0_A, in_bB, u1, lam1_s_k7, f_ch_m, m_max=30)
        sp32, _ = cw_tail_small(mat32, E0, e0_A, [], u32, lam32_s_k7, f_ch_m, m_max=20)
        eh = 9.0 * sp1 + 16.0 * sp32 + 2.0 * pure_ge5
        sw_ef = (
            4.0 * root_odd_fac * (kv0 - 1) * c_by_k[kv0] * (2.0 ** (2.0 / 3.0)) * ea * u12 / 2.0
            * sw_m_m[kv0] * (float(np.max(g_sw[kv0])) ** 0.5)
        ) if kv0 >= 2 else 0.0
        pc = att_pen * upg_map[kv0]
        for p in range(degA):
            kp = nk[p]
            r1 = [i for i in range(degA) if i != p]
            v1_ = pc * (4.0 * root_odd_fac * float(np.sum(Snr[np.ix_(r1, r1)])) + eh + sw_ef * float(np.sum(clnre[r1])))
            if v1_ > mu1_req[kv0, kp]:
                mu1_req[kv0, kp] = v1_
            for q in range(p + 1, degA):
                kq = nk[q]
                ka, kb = (kp, kq) if kp <= kq else (kq, kp)
                r2 = [i for i in range(degA) if i not in (p, q)]
                v2_ = pc * (4.0 * root_odd_fac * float(np.sum(Snr[np.ix_(r2, r2)])) + eh + sw_ef * float(np.sum(clnre[r2])))
                if v2_ > mu2_req[kv0, ka, kb]:
                    mu2_req[kv0, ka, kb] = mu2_req[kv0, kb, ka] = v2_
                if kv0 == 1:
                    a, b_, c_, d_ = r2

                    def pw(i, j):
                        return 4.0 * root_odd_fac * (Snr[i, j] + Snr[j, i])

                    v2n = (
                        (att_pen * att_pen_23 * upg_map[1])
                        * (pw(a, b_) * pw(c_, d_) + pw(a, c_) * pw(b_, d_) + pw(a, d_) * pw(b_, c_))
                        + 0.5 * (eh ** 2)
                    )
                    if v2n > mu2_2nd_req[ka, kb]:
                        mu2_2nd_req[ka, kb] = mu2_2nd_req[kb, ka] = v2n

        E_out[kv0] = 1.0 + 4.0 * root_odd_fac * float(np.sum(Sf)) + eh
        b212 = (1.0 / c_by_k[kv0] if kv0 >= 2 else 0.0) * (2.0 ** (1.0 / 3.0))
        b21 = (1.0 / c_by_k[kv0] if kv0 >= 2 else 0.0) * (3.0 ** (1.0 / 3.0))
        cl_out[kv0] = (2.0 * root_odd_fac * b212 * float(np.sum(cle)) + 3.0 * b21 * cl1 + 2.0 * pure_ge5) if kv0 >= 2 else 0.0

    max_rat = max(
        float(np.max(mu2_req / np.maximum(1e-12, mu2_cert))),
        float(np.max(mu2_2nd_req / np.maximum(1e-12, mu2_2nd_cert))),
        float(np.max(mu1_req / np.maximum(1e-12, mu1_cert))),
    )
    ok_mc = bool(np.all(mu2_req <= mu2_cert) and np.all(mu2_2nd_req <= mu2_2nd_cert) and np.all(mu1_req <= mu1_cert))
    dt_2g = time.time() - t_2g
    dt_s2 = time.time() - t0_s2
    print(f"  [2G] FE_UPWARD bn_id-simple DFS (m<={exact_m_max}, hits={total_dfs_hits:,d}): "
          f"max_rat={max_rat:.5f}, ok_mc={ok_mc} (2G={dt_2g:.2f}s, total S2={dt_s2:.2f}s)", flush=True)
    assert ok_mc and max_rat <= 1.0
    timings = {"prop": dt_prop, "dfs_2g": dt_2g, "s2_total": dt_s2}
    return E_out, cl_out, rho_rig, rho_tail, max_rat, max_p_act, max_vis, total_dfs_hits, timings


def main():
    ap = argparse.ArgumentParser(description="Certify 4D Wilson SU(2) vs U(1) separation at beta = 1.026.")
    ap.add_argument("--beta", type=float, default=1.026)
    ap.add_argument("--c4", type=float, default=1.124)
    ap.add_argument("--c3", type=float, default=1.071)
    ap.add_argument("--c2", type=float, default=0.388)
    ap.add_argument("--m43", type=float, default=1.0075)
    ap.add_argument("--m32", type=float, default=1.0440)
    ap.add_argument("--m22", type=float, default=1.0152)
    ap.add_argument("--p-act-cap", type=float, default=0.2850)
    ap.add_argument("--th-mc", type=float, default=0.412)
    ap.add_argument("--m-exact", type=int, default=48)
    ap.add_argument("--exact-m-max", type=int, default=12)
    ap.add_argument("--n-sub-iv", type=int, default=2400)
    ap.add_argument("--dmax", type=int, default=11)
    ap.add_argument("--dmax-v", type=int, default=13)
    ap.add_argument("--backend", choices=["auto", "cpu", "metal"], default="auto")
    ap.add_argument("--mode", choices=["cert-gpu", "cert-cpu", "explore"], default="cert-gpu")
    ap.add_argument("--cache-dir", type=str, default=str(_ROOT_DIR / ".scratch" / "ymcore_cache"))
    ap.add_argument("--json-out", type=str, default=None)
    args = ap.parse_args()

    t_all = time.time()
    ymcore.init(0)
    st = ymcore.self_test()
    print("=" * 78, flush=True)
    print(f"certified 4D SU(2) sharp runner (beta={args.beta}, mode={args.mode}, "
          f"P-cores={st['pcore_threads']}, metal={st['metal_device']} ok={st['metal_ok']})", flush=True)
    print("=" * 78, flush=True)

    (max_eta, om1_ex, om2_ex_ratio, cm_BL), t_s0 = verify_section_0()
    n_com_splits, t_s0b = verify_sharp_com_rational()
    lam12_lt, lam1_lt, lam32_lt, _, _, max_iv_def, t_s1 = compute_section_1_fast(
        args.beta, K=7, use_iv=True, n_sub_iv=args.n_sub_iv,
    )
    sq4_map, u3_map, _, _ = ymcore.su2_sq4_u3_tables(args.beta, n_th=721, n_al=37)

    t_g0 = time.time()
    graph = ymcore.SymGraph.hypercube_no8(L=4, mem_depth=7, cache_dir=args.cache_dir, reorder_bfs=True)
    t_geom = time.time() - t_g0
    backend = "cpu" if args.mode == "cert-cpu" else args.backend
    tx = ymcore.TransferEngine(graph, backend=backend)
    link_id_map, adj_mat = build_link_adj_l4()

    MU2, MU2_2ND, MU1 = default_mu_cert_1022(scale=1.0)
    C_TUP = (args.c4, args.c3, args.c2)
    M_TUP = (args.m43, args.m43, args.m32, args.m22)
    A_KP = 0.0002

    with tempfile.TemporaryDirectory() as tmpdir:
        dfs_lib = compile_directed_dfs(tmpdir)
        E_out, cl_out, rho_rig, rho_tail, max_rat, max_p_act, max_vis, dfs_hits, t2 = run_section_2_sharp(
            args.beta, C_TUP, M_TUP, A_KP, args.th_mc, args.p_act_cap,
            MU2, MU2_2ND, MU1, om1_ex, om2_ex_ratio, cm_BL,
            lam12_lt, lam1_lt, lam32_lt, sq4_map, u3_map,
            graph, tx, dfs_lib, link_id_map, adj_mat,
            M_EXACT=args.m_exact, M_Q_END=140,
            exact_m_max=args.exact_m_max, exact_indep_max=10,
            rigor_mode=args.mode,
        )

    s3 = ymcore.section3_solve(
        args.beta, M_TUP, C_TUP,
        (E_out[4], E_out[3], E_out[2]), (cl_out[4], cl_out[3], cl_out[2]),
        max_eta, a_kp=A_KP, th43=0.55, th32=0.40,
        dmax=args.dmax, dmax_v=args.dmax_v,
        use_exact_k4_std=True, full_audit=True, exact_gmp_6j=True,
    )
    print(f"  [3] ymcore exact GMP 6j^2 (DMAX={args.dmax}, exact_std=True) in {s3['wall_sec']:.2f}s: "
          f"std4_ub={s3['std4_ub']:.4f}, core_max={s3['core_max']:.5f}, "
          f"audit_37_max={s3['audit_37_max']:.5f} ({s3['audit_37_worst'][0]}), "
          f"kt={s3['kt_verified']}, ok_M={s3['ok_M']}", flush=True)
    assert s3["converged"] and s3["kt_verified"] and s3["ok_M"] and s3["core_max"] < 1.0 and s3["audit_37_max"] < 1.0

    ctrl = ymcore.section4_controls(args.beta, C_TUP)
    print(f"  [4] ymcore Gate-1 controls in {ctrl['wall_sec']:.3f}s: "
          f"exact_su2={tuple(round(x, 4) for x in ctrl['exact_su2_bare'])}, "
          f"ab43_inf={ctrl['global_inf_ab43']:.5f} > 1.0", flush=True)

    wall_total = time.time() - t_all
    summary = {
        "beta": args.beta,
        "backend": tx.active_backend,
        "rigor_mode": args.mode,
        "credits": list(C_TUP),
        "M_used": list(M_TUP),
        "M_req": list(s3["M_req"]),
        "a_kp": A_KP,
        "th_mc": args.th_mc,
        "p_act": max_p_act,
        "p_act_cap": args.p_act_cap,
        "max_vis": max_vis,
        "use_iv": True,
        "max_iv_lp_deficit": max_iv_def,
        "m_exact": args.m_exact,
        "exact_m_max": args.exact_m_max,
        "dfs_directed_hits": dfs_hits,
        "sharp_com_splits_verified": n_com_splits,
        "sharp_com_rule": "1 (k=1), 2*sqrt(2) (k=2), 503/100 (k=3), 19*k^2 (k>=4)",
        "rho_rig": rho_rig,
        "rho_tail": rho_tail,
        "max_rat": max_rat,
        "E": {"E4": E_out[4], "E3": E_out[3], "E2": E_out[2]},
        "cl": {"cl4": cl_out[4], "cl3": cl_out[3], "cl2": cl_out[2]},
        "std4_ub_exact_6j2": s3["std4_ub"],
        "core_5": s3["core_5"],
        "core_max": s3["core_max"],
        "audit_37_max": s3["audit_37_max"],
        "audit_37_worst": s3["audit_37_worst"],
        "dmax": args.dmax,
        "controls": {k: v for k, v in ctrl.items() if k != "wall_sec"},
        "timings_sec": {
            "section_0": round(t_s0 + t_s0b, 3),
            "section_1_mpfr_iv": round(t_s1, 3),
            "symgraph_build_or_load": round(t_geom, 3),
            "section_2_prop_192_tail": round(t2["prop"], 3),
            "section_2_dfs_2g": round(t2["dfs_2g"], 3),
            "section_2_total": round(t2["s2_total"], 3),
            "section_3_6j2": round(s3["wall_sec"], 3),
            "section_4_controls": round(ctrl["wall_sec"], 3),
            "wall_total": round(wall_total, 3),
        },
        "wall_seconds": wall_total,
    }
    enforce_gate1_controls(summary)

    if args.json_out:
        with open(args.json_out, "w") as f:
            json.dump(summary, f, indent=2)

    print("=" * 78, flush=True)
    print(f"CERTIFIED SUMMARY (beta={args.beta}, backend={tx.active_backend}, mode={args.mode}):", flush=True)
    print(f"  credits        : c = {C_TUP}", flush=True)
    print(f"  link norms     : M_req = {tuple(round(x, 5) for x in s3['M_req'])} <= M_used = {M_TUP}", flush=True)
    print(f"  no-8-ALL (dir) : rho = {rho_rig:.5f}, rho_tail = {rho_tail:.5f} < 1, max_rat = {max_rat:.5f} <= 1", flush=True)
    print(f"  Wigner 6j^2    : core_max = {s3['core_max']:.5f} < 1, audit_37_max = {s3['audit_37_max']:.5f} < 1", flush=True)
    print(f"  Gate-1 control : U(1) diverges, Abelianized K4&K3 global inf >= {ctrl['global_inf_ab43']:.5f} > 1", flush=True)
    print(f"  wall time      : {wall_total:.2f}s", flush=True)
    print("=" * 78, flush=True)

    tx.close()
    graph.close()


if __name__ == "__main__":
    main()
