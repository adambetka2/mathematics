import numpy as np
import time

rng = np.random.default_rng(20261220)

def qmul(a, b):
    a0, a1, a2, a3 = a[..., 0], a[..., 1], a[..., 2], a[..., 3]
    b0, b1, b2, b3 = b[..., 0], b[..., 1], b[..., 2], b[..., 3]
    return np.stack([
        a0*b0 - a1*b1 - a2*b2 - a3*b3,
        a0*b1 + a1*b0 + a2*b3 - a3*b2,
        a0*b2 - a1*b3 + a2*b0 + a3*b1,
        a0*b3 + a1*b2 - a2*b1 + a3*b0,
    ], axis=-1)

def qconj(a):
    res = a.copy()
    res[..., 1:] *= -1.0
    return res

def qrand(shape=()):
    v = rng.normal(size=shape + (4,))
    return v / np.linalg.norm(v, axis=-1, keepdims=True)

def qexp(xi):
    norm = np.linalg.norm(xi, axis=-1, keepdims=True)
    c = np.cos(norm)
    s = np.where(norm > 1e-12, np.sin(norm) / np.where(norm > 1e-12, norm, 1.0), 1.0 - norm**2/6.0)
    return np.concatenate([c, s * xi], axis=-1)

sites = [(a,b,c,d) for a in range(3) for b in range(3) for c in range(3) for d in range(3)]
links = []
link_idx = {}
link_level = []
for x in sites:
    for mu in range(4):
        if x[mu] < 2:
            idx = len(links)
            links.append((x, mu))
            link_idx[(x, mu)] = idx
            lvl = sum(1 for nu in range(4) if nu != mu and x[nu] in (0, 2))
            link_level.append(lvl)
link_level = np.array(link_level)
plaqs = []
for x in sites:
    for mu in range(4):
        for nu in range(mu+1, 4):
            if x[mu] < 2 and x[nu] < 2:
                xp = list(x); xp[mu] += 1; xp = tuple(xp)
                xq = list(x); xq[nu] += 1; xq = tuple(xq)
                plaqs.append((link_idx[(x, mu)], link_idx[(xp, nu)],
                              link_idx[(xq, mu)], link_idx[(x, nu)]))
plaqs = np.array(plaqs)
star_idx = np.where(link_level == 0)[0]
interior_all_idx = np.where(link_level < 3)[0]

def build_staple_table(free_idx):
    table = []
    for e in free_idx:
        rows = []
        for p_i, (e1, e2, e3, e4) in enumerate(plaqs):
            if e1 == e: rows.append((0, e4, e3, e2))
            elif e2 == e: rows.append((1, e1, e4, e3))
            elif e3 == e: rows.append((2, e4, e1, e2))
            elif e4 == e: rows.append((3, e1, e2, e3))
        table.append((e, rows))
    return table

def batch_optimize(U_batch, free_idx, table, n_steps=150):
    U = U_batch.copy()
    for it in range(n_steps):
        max_chg = 0.0
        for e, rows in table:
            S = np.zeros((U.shape[0], 4))
            for pos, a, b, c in rows:
                if pos == 0:   st = qmul(U[:, a], qmul(U[:, b], qconj(U[:, c])))
                elif pos == 1: st = qmul(qconj(U[:, a]), qmul(U[:, b], U[:, c]))
                elif pos == 2: st = qmul(qconj(U[:, a]), qmul(U[:, b], U[:, c]))
                else:          st = qmul(U[:, a], qmul(U[:, b], qconj(U[:, c])))
                S += st
            nS = np.linalg.norm(S, axis=-1, keepdims=True)
            nu = np.where(nS > 1e-13, S / np.where(nS > 1e-13, nS, 1.0), U[:, e])
            chg = np.max(np.linalg.norm(nu - U[:, e], axis=-1))
            if chg > max_chg: max_chg = chg
            U[:, e] = nu
        if max_chg < 1e-10:
            break
    p = qmul(qmul(U[:, plaqs[:,0]], U[:, plaqs[:,1]]),
             qmul(qconj(U[:, plaqs[:,2]]), qconj(U[:, plaqs[:,3]])))
    E = np.sum(1.0 - p[:, :, 0], axis=1)
    return U, E

t0 = time.time()
print("=" * 78)
print("TEST 1: 4D [0,2]^4 CONDITIONAL LANDSCAPE (SMALL-FIELD vs HAAR BOUNDARIES)")
print("=" * 78)
star_table = build_staple_table(star_idx)
int_table = build_staple_table(interior_all_idx)

for label, eps in [("small-field eps=0.2", 0.2), ("small-field eps=0.4", 0.4),
                   ("moderate eps=0.6", 0.6), ("strong eps=0.9", 0.9),
                   ("very strong eps=1.3", 1.3), ("full Haar", None)]:
    n_trials, n_starts = 50, 10
    spurious = 0; max_gap = 0.0; max_pdef = 0.0
    for tr in range(n_trials):
        if eps is None: U_bg = qrand((len(links),))
        else: U_bg = qexp(rng.normal(scale=eps, size=(len(links), 3)))
        U_batch = np.tile(U_bg, (n_starts, 1, 1))
        U_batch[:, star_idx] = qrand((n_starts, len(star_idx)))
        _, Es = batch_optimize(U_batch, star_idx, star_table, n_steps=200)
        gap = Es.max() - Es.min()
        if gap > 1e-5:
            spurious += 1; max_gap = max(max_gap, gap)
    print(f"  8-link star ({label:20s}): spurious={spurious:2d}/{n_trials}, max_gap={max_gap:.5f}")

print("\nFull 152 interior links of [0,2]^4 given fixed coarse 1-skeleton:")
for label, eps in [("small-field eps=0.2", 0.2), ("moderate eps=0.5", 0.5),
                   ("strong eps=0.8", 0.8), ("full Haar 1-skel", None)]:
    n_trials, n_starts = 15, 6
    spurious = 0; max_gap = 0.0
    for tr in range(n_trials):
        if eps is None: U_bg = qrand((len(links),))
        else: U_bg = qexp(rng.normal(scale=eps, size=(len(links), 3)))
        U_batch = np.tile(U_bg, (n_starts, 1, 1))
        U_batch[:, interior_all_idx] = qrand((n_starts, len(interior_all_idx)))
        _, Es = batch_optimize(U_batch, interior_all_idx, int_table, n_steps=250)
        gap = Es.max() - Es.min()
        if gap > 1e-4:
            spurious += 1; max_gap = max(max_gap, gap)
    print(f"  152-link interior ({label:18s}): spurious={spurious:2d}/{n_trials}, max_gap={max_gap:.5f}")

print(f"  (Test 1 elapsed: {time.time()-t0:.1f}s)")

print("\n" + "=" * 78)
print("TEST 2: BENIGN 4-VERTEX SU(2) SYSTEMS — CONNECTED vs DISCONNECTED GLOBAL MIN")
print("=" * 78)

def batch_opt_4v(w, B, n_starts=20):
    u = qrand((n_starts, 4))
    for _ in range(300):
        max_chg = 0.0
        for a in range(4):
            S = np.zeros((n_starts, 4))
            for b in range(4):
                if b != a and w[a, b] != 0.0:
                    S += w[a, b] * qmul(u[:, b], qconj(B[a, b])[None, :])
            nS = np.linalg.norm(S, axis=-1, keepdims=True)
            nu = np.where(nS > 1e-13, S / np.where(nS > 1e-13, nS, 1.0), u[:, a])
            max_chg = max(max_chg, np.max(np.linalg.norm(nu - u[:, a], axis=-1)))
            u[:, a] = nu
        if max_chg < 1e-11:
            break
    E = np.zeros(n_starts)
    sigs = []
    for a in range(4):
        for b in range(a+1, 4):
            p = qmul(qmul(u[:, a], B[a, b][None, :]), qconj(u[:, b]))
            E += w[a, b] * (1.0 - p[:, 0])
            sigs.append(p[:, 0])
    return E, u, np.stack(sigs, axis=1)

cases = [
    ("Random Haar K4 (w=+1)", 60),
    ("Random signed K4 (w=+-1, Haar B)", 60),
    ("2x2 cycle w=+1, holonomy=-I (2D block!)", 10),
    ("Pure Z_2 frustrated K4 (w=+1, B in {+1,-1})", 40),
    ("Quaternionic i,j,k K4", 10),
]
for name, n_tr in cases:
    n_sp = 0; n_dist = 0; n_disc_path = 0
    for tr in range(n_tr):
        B = np.tile([1.,0.,0.,0.], (4,4,1))
        if "Random Haar" in name:
            w = np.ones((4,4)) - np.eye(4)
            for a in range(4):
                for b in range(a+1, 4): B[a,b] = qrand(); B[b,a] = qconj(B[a,b])
        elif "signed" in name:
            w = rng.choice([-1.0, 1.0], size=(4,4)); w = np.triu(w, 1); w = w + w.T
            for a in range(4):
                for b in range(a+1, 4): B[a,b] = qrand(); B[b,a] = qconj(B[a,b])
        elif "cycle" in name:
            w = np.zeros((4,4))
            for a in range(4): w[a, (a+1)%4] = w[(a+1)%4, a] = 1.0
            B[0,1] = np.array([-1.,0.,0.,0.]); B[1,0] = B[0,1]
        elif "Z_2" in name:
            w = np.ones((4,4)) - np.eye(4)
            for a in range(4):
                for b in range(a+1, 4):
                    s = rng.choice([-1.0, 1.0])
                    B[a,b] = np.array([s,0.,0.,0.]); B[b,a] = B[a,b]
        else:
            w = np.ones((4,4)) - np.eye(4)
            B[0,1] = np.array([0.,1.,0.,0.]); B[1,0] = qconj(B[0,1])
            B[1,2] = np.array([0.,0.,1.,0.]); B[2,1] = qconj(B[1,2])
            B[2,3] = np.array([0.,0.,0.,1.]); B[3,2] = qconj(B[2,3])
            B[0,2] = np.array([0.,0.,1.,0.]); B[2,0] = qconj(B[0,2])
        E, u, sigs = batch_opt_4v(w, B, n_starts=16)
        if E.max() - E.min() > 1e-4:
            n_sp += 1
        spread = np.max(np.linalg.norm(sigs - sigs[0], axis=1))
        if spread > 1e-3:
            n_dist += 1
            i0 = 0
            i1 = np.argmax(np.linalg.norm(sigs - sigs[0], axis=1))
            u0 = u[i0]; u1 = u[i1]
            q = qmul(u0[0], qconj(u1[0]))
            u1_al = qmul(q[None, :], u1)
            um = 0.5 * (u0 + u1_al)
            nm = np.linalg.norm(um, axis=-1, keepdims=True)
            if np.all(nm > 1e-6):
                um = um / nm
                Em = sum(w[a,b]*(1.0 - qmul(qmul(um[a], B[a,b]), qconj(um[b]))[0])
                         for a in range(4) for b in range(a+1, 4))
                if Em > E.min() + 1e-3:
                    n_disc_path += 1
    print(f"  {name:44s}: spurious={n_sp}/{n_tr}, distinct_sigs={n_dist}/{n_tr}, mid_barrier={n_disc_path}")

print("\n" + "=" * 78)
print("TEST 3: LITERAL 4D 8-LINK STAR HESSIAN MIN PHYSICAL EIGENVALUE (21 DOF)")
print("=" * 78)
star_set = set(star_idx.tolist())
star_plaqs = np.array([p for p in plaqs if any(e in star_set for e in p)])

def star_hess_eigs(U_min):
    def act(xi_flat):
        U = U_min.copy()
        U[star_idx] = qmul(qexp(xi_flat.reshape(8, 3)), U_min[star_idx])
        p = qmul(qmul(U[star_plaqs[:,0]], U[star_plaqs[:,1]]),
                 qmul(qconj(U[star_plaqs[:,2]]), qconj(U[star_plaqs[:,3]])))
        return np.sum(1.0 - p[:, 0])
    dim = 24; H = np.zeros((dim, dim)); eps = 1e-4; f0 = act(np.zeros(dim))
    for i in range(dim):
        ei = np.zeros(dim); ei[i] = eps
        H[i, i] = (act(ei) - 2*f0 + act(-ei)) / eps**2
        for j in range(i+1, dim):
            ej = np.zeros(dim); ej[j] = eps
            v = (act(ei+ej) - act(ei-ej) - act(-ei+ej) + act(-ei-ej)) / (4*eps**2)
            H[i, j] = H[j, i] = v
    return np.linalg.eigvalsh(H)

for label, mode in [("flat (eps=0)", 0.0), ("small eps=0.15", 0.15), ("small eps=0.3", 0.3),
                    ("mod eps=0.6", 0.6), ("full Haar", "haar"), ("Z_2 vortex", "z2")]:
    mins = []
    for tr in range(12):
        if mode == 0.0: U_bg = np.tile([1.,0.,0.,0.], (len(links), 1))
        elif mode == "haar": U_bg = qrand((len(links),))
        elif mode == "z2":
            U_bg = np.tile([1.,0.,0.,0.], (len(links), 1))
            U_bg[:, 0] = rng.choice([-1.0, 1.0], size=len(links))
        else: U_bg = qexp(rng.normal(scale=mode, size=(len(links), 3)))
        U_b = np.tile(U_bg, (6, 1, 1)); U_b[:, star_idx] = qrand((6, 8))
        U_o, Es = batch_optimize(U_b, star_idx, star_table, n_steps=250)
        U_best = U_o[np.argmin(Es)]
        eigs = star_hess_eigs(U_best)
        mins.append(eigs[3])
    print(f"  8-link star ({label:14s}): 4th eig min={min(mins):.5f}, med={np.median(mins):.5f}, max={max(mins):.5f}")

print("\n" + "=" * 78)
print("TEST 4: ZEGARLINSKI / TWO-SCALE INTERACTION NORM ON 4D SU(2) AS BETA GROWS")
print("=" * 78)

A_k = np.ones((8, 8))
for mu in range(4):
    A_k[2*mu:2*mu+2, 2*mu:2*mu+2] = 0.0
H_ss = 6.0 * np.eye(8) - A_k
eigs_H = np.linalg.eigvalsh(H_ss)
H_pinv = np.linalg.pinv(H_ss)

bdry_links = sorted(list(set(e for p in star_plaqs for e in p if e not in star_set)))
print(f"  Literal 4D 8-link star touches {len(star_plaqs)} plaquettes and {len(bdry_links)} distinct boundary links.")
star_pos = {e: i for i, e in enumerate(star_idx)}
bdry_pos = {e: i for i, e in enumerate(bdry_links)}
H_sb = np.zeros((8, len(bdry_links)))
for (e1, e2, e3, e4) in star_plaqs:
    terms = [(e1, +1.0), (e2, +1.0), (e3, -1.0), (e4, -1.0)]
    for e_s, sg_s in terms:
        if e_s in star_pos:
            for e_b, sg_b in terms:
                if e_b in bdry_pos:
                    H_sb[star_pos[e_s], bdry_pos[e_b]] += sg_s * sg_b

H_ss_exact = np.zeros((8, 8))
for (e1, e2, e3, e4) in star_plaqs:
    terms = [(e1, +1.0), (e2, +1.0), (e3, -1.0), (e4, -1.0)]
    for ea, sa in terms:
        if ea in star_pos:
            for eb, sb in terms:
                if eb in star_pos:
                    H_ss_exact[star_pos[ea], star_pos[eb]] += sa * sb
R = -np.linalg.pinv(H_ss_exact) @ H_sb
row_l1 = np.sum(np.abs(R), axis=1)
e_out = star_pos[link_idx[((1,1,1,1), 0)]]
e_in  = star_pos[link_idx[((0,1,1,1), 0)]]
coarse_line_sens = R[e_out] + R[e_in]
print(f"  Exact flat H_ss_exact eigenvalues: {np.round(np.linalg.eigvalsh(H_ss_exact), 4)}")
print(f"  Per-link L1 boundary sensitivity (beta->infty): min={row_l1.min():.4f}, max={row_l1.max():.4f} (need < 1 for Dobrushin!)")
print(f"  Gauge-invariant 2-link coarse line L1 sensitivity: {np.sum(np.abs(coarse_line_sens)):.4f} (2-link scale => Dobrushin needs < 2.0!)")
print(f"  L2 spectral norm ||R||_op = {np.linalg.svd(R, compute_uv=False)[0]:.4f}")
print(f"  Total elapsed: {time.time()-t0:.1f}s")
