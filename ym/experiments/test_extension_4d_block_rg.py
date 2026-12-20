"""
Fast, decisive acid-test of whether Quaternionic Benignity / Gross Pinned-Loop LSI
can extend to close the 4D SU(2) mass-gap / multiscale RG bottleneck.

Tests FOUR concrete, sharp questions on literal 4D SU(2):
  Test 1: Literal 4D 8-link site-star [0,2]^4 conditional landscape (small-field vs Haar)
          AND full 152-link interior of [0,2]^4 given fixed coarse 1-skeleton!
  Test 2: Can a BENIGN 4-vertex SU(2) system (PROVED zero spurious local minima in Part 3!)
          have DISCONNECTED equal-energy global minima (or vanishing Hessian)?
  Test 3: Exact physical Hessian spectrum (21 non-gauge DOF) of the literal 4D 8-link
          site-star at global min as a function of boundary defect (flat -> small-field -> Haar -> Z_2)!
  Test 4: Exact 4D small-field vs large-field conditional spectral gap / curvature &
          exact test of whether ANY single-scale or block-level benignity / Bakry-Emery /
          Polchinski / Zegarlinski mechanism can close the 4D mass gap WITHOUT iterated
          multiscale polymer RG!
"""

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

# ---- Build [0,2]^4 hypercube ----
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

# Precompute staple tables for fast vectorized updates across B batch elements!
def build_staple_table(free_idx):
    # For each e in free_idx, list of (pos, a, b, c) where optimal U[e] += staple
    table = []
    for e in free_idx:
        rows = []
        for p_i, (e1, e2, e3, e4) in enumerate(plaqs):
            if e1 == e: rows.append((0, e4, e3, e2)) # U4 U3 U2^*
            elif e2 == e: rows.append((1, e1, e4, e3)) # U1^* U4 U3
            elif e3 == e: rows.append((2, e4, e1, e2)) # U4^* U1 U2
            elif e4 == e: rows.append((3, e1, e2, e3)) # U1 U2 U3^*
        table.append((e, rows))
    return table

def batch_optimize(U_batch, free_idx, table, n_steps=150):
    """U_batch: shape (B, n_links, 4). Vectorized exact coordinate descent."""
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

# Test 1A: 8-link site-star across boundary strengths
for label, eps in [("small-field eps=0.2", 0.2), ("small-field eps=0.4", 0.4),
                   ("moderate eps=0.6", 0.6), ("strong eps=0.9", 0.9),
                   ("very strong eps=1.3", 1.3), ("full Haar", None)]:
    n_trials, n_starts = 50, 10
    spurious = 0; max_gap = 0.0; max_pdef = 0.0
    for tr in range(n_trials):
        if eps is None: U_bg = qrand((len(links),))
        else: U_bg = qexp(rng.normal(scale=eps, size=(len(links), 3)))
        # Measure boundary plaquette defect (plaquettes NOT touching star)
        U_batch = np.tile(U_bg, (n_starts, 1, 1))
        U_batch[:, star_idx] = qrand((n_starts, len(star_idx)))
        _, Es = batch_optimize(U_batch, star_idx, star_table, n_steps=200)
        gap = Es.max() - Es.min()
        if gap > 1e-5:
            spurious += 1; max_gap = max(max_gap, gap)
    print(f"  8-link star ({label:20s}): spurious={spurious:2d}/{n_trials}, max_gap={max_gap:.5f}")

# Test 1B: Full 152 interior links of [0,2]^4 given fixed coarse 1-skeleton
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

# ==============================================================================
# TEST 2: CAN A BENIGN 4-VERTEX SU(2) SYSTEM HAVE DISCONNECTED EQUAL-ENERGY
#         GLOBAL MINIMA (Z_2 DOUBLE WELL => EXPONENTIALLY SMALL SPECTRAL GAP)?!
# ==============================================================================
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

# Test 2A: Generic Haar K_4, signed K_4, frustrated Z_2 K_4 (all edge weights +1, one triangle = -1)
# AND a 4-vertex Z_2 double well candidate: B_{01} = B_{23} = 1, B_{02} = B_{13} = i, B_{03} = j, B_{12} = k!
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
            # Check midpoint geodesic energy barrier between two distinct global mins!
            i0 = 0
            i1 = np.argmax(np.linalg.norm(sigs - sigs[0], axis=1))
            # Check if 2nd-order local min is unique up to gauge, or genuinely disconnected
            # Try straight chordal interpolation normalized to S^3 (after global align u[0])
            u0 = u[i0]; u1 = u[i1]
            # Align u1[0] to u0[0] via global left mult q = u0[0] * u1[0]^*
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

# ==============================================================================
# TEST 3: LITERAL 4D 8-LINK STAR PHYSICAL HESSIAN MIN EIGENVALUE (21 NON-GAUGE DOF)
# ==============================================================================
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
        mins.append(eigs[3]) # skip 3 exact gauge zero modes
    print(f"  8-link star ({label:14s}): 4th eig min={min(mins):.5f}, med={np.median(mins):.5f}, max={max(mins):.5f}")

# ==============================================================================
# TEST 4: 4D MULTISCALE / ZEGARLINSKI OBSTRUCTION CHECK
# Measure the ACTUAL 4D SU(2) 2x2x2x2 block-averaged coarse coupling & Dobrushin
# contraction at beta = 0.25, 0.5, 1.0, 2.2 on a 2^4-block!
# Question: Even if EVERY 4-link sub-block has ZERO spurious local minima and
# uniform LSI, what is the Dobrushin/Zegarlinski interaction norm between adjacent
# blocks as beta grows?!
# ==============================================================================
print("\n" + "=" * 78)
print("TEST 4: ZEGARLINSKI / TWO-SCALE INTERACTION NORM ON 4D SU(2) AS BETA GROWS")
print("=" * 78)
# On a 4D lattice, take the 2-link pinned bridge (N=2) or 8-link site-star:
# In the small-field regime (large beta), when you perturb ONE boundary link of an
# 8-link star by delta_xi, how much does the conditional expectation E[U_star | U_bdry]
# move?! By harmonic/Laplace exact response at beta -> infty:
#   delta U_star = (-H_star)^{-1} H_{star, bdry} delta U_bdry !
# Notice the factor of beta CANCELS COMPLETELY in H_star^{-1} H_{star, bdry}!!
# Let's compute the EXACT harmonic Dobrushin/Zegarlinski sensitivity matrix sum
# || (-H_star)^{-1} H_{star, bdry} || for 1-link, 4-link (2D star), and 8-link (4D star)!!
# Wait: for 1-link (a single link in 4D touching 6 plaquettes, 18 neighbor links):
#   At beta -> infty, U_e = argmin sum_{p=1}^6 (1 - Re(U_e S_p^*)), so
#   delta U_e = (1/6) sum_{p=1}^6 (delta U_{p,1} + delta U_{p,2} - delta U_{p,3})!
#   Sum of absolute sensitivities over the 18 neighbor links = 18 * (1/6) = 3.0 > 1!!
# What about the 8-link 4D site-star (after fixing center-site gauge, 24 plaquettes,
# 48 boundary links)? Let's compute the EXACT beta -> infty sensitivity sum!!

# In flat background (U = 1), compute the 24x24 star Hessian H_ss and 24x(3*48) coupling H_sb
# Actually even simpler: by symmetry in flat background, all 3 color components decouple!
# So it's a scalar 8x8 matrix H_ss (rank 7, 1 gauge mode = all-ones? No, outgoing=+1, incoming=-1!)
# On the 8 star links d = (mu, b), the 24 star plaquettes couple every pair (mu, b1)-(nu, b2)
# with mu != nu with weight 1:
#   E_plaq(mu, b1; nu, b2) = (A_{mu,b1} - A_{nu,b2} + C_{mu,b1,nu,b2})^2 / 2
# where C_{mu,b1,nu,b2} = sum of the 2 exterior corner links (with signs)!
# So H_ss = 6 I_8 - A(K_{2,2,2,2})!
# Wait: A(K_{2,2,2,2}) has eigenvalues:
#   +6 (mult 1, all-ones = center-site gauge mode!),
#   0  (mult 4, difference of +mu and -mu links!),
#   -2 (mult 3, orthogonal to all-ones across the 4 directions)!
# So H_ss = 6 I_8 - A(K_{2,2,2,2}) has eigenvalues:
#   0 (mult 1, gauge), 6 (mult 4), 8 (mult 3)!
# Look at the sensitivity of star link d_0 = (0, +) to ALL 48 boundary links (in Coulomb gauge
# sum_d A_d = 0, i.e., pseudo-inverse H_ss^+):
A_k = np.ones((8, 8))
for mu in range(4):
    A_k[2*mu:2*mu+2, 2*mu:2*mu+2] = 0.0
H_ss = 6.0 * np.eye(8) - A_k
eigs_H = np.linalg.eigvalsh(H_ss)
H_pinv = np.linalg.pinv(H_ss)

# Each of the 24 plaquettes (mu<nu, b1, b2) has 2 exterior links (each appearing in 1 star plaq
# with coupling +1 or -1 to A_{mu,b1} - A_{nu,b2}).
# Wait: does an exterior link appear in MORE than 1 star plaquette?
# Let's check directly on the literal [0,2]^4 hypercube!
bdry_links = sorted(list(set(e for p in star_plaqs for e in p if e not in star_set)))
print(f"  Literal 4D 8-link star touches {len(star_plaqs)} plaquettes and {len(bdry_links)} distinct boundary links.")
# Build exact 8 x len(bdry_links) coupling matrix H_sb in flat background:
# orient star links outgoing from center: (x, mu) has sign +1, (x-e_mu, mu) has sign -1
star_pos = {e: i for i, e in enumerate(star_idx)}
bdry_pos = {e: i for i, e in enumerate(bdry_links)}
H_sb = np.zeros((8, len(bdry_links)))
# plaq = U1 U2 U3^* U4^* -> linear cur = A1 + A2 - A3 - A4
# S = 1/2 sum_p (A1 + A2 - A3 - A4)^2
# Cross term with star links: for each plaq, sum_{s in p, b in p} sgn(s)*sgn(b) A_s A_b
for (e1, e2, e3, e4) in star_plaqs:
    terms = [(e1, +1.0), (e2, +1.0), (e3, -1.0), (e4, -1.0)]
    for e_s, sg_s in terms:
        if e_s in star_pos:
            for e_b, sg_b in terms:
                if e_b in bdry_pos:
                    H_sb[star_pos[e_s], bdry_pos[e_b]] += sg_s * sg_b

# Response matrix R = -H_ss^+ H_sb (gauge-fixed to sum_s A_s = 0, actually check signs!)
# Wait: gauge mode at center x=(1,1,1,1): U(x,mu) -> g U(x,mu), U(x-e_mu,mu) -> U(x-e_mu,mu) g^{-1}
# In linear A, (x,mu) shifts by +g, (x-e_mu,mu) shifts by -g!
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
# Also check gauge-invariant difference (e.g. A_{x,0} + A_{x-e0,0}, which is a 2-link coarse line!)
# Wait: under gauge at x, A(x,0) -> A+g, A(x-e0,0) -> A-g, so A(x,0) + A(x-e0,0) is GAUGE INVARIANT!
# Compute L1 sensitivity of the 2-link gauge-invariant line (A(x,0) + A(x-e0,0)) to the 48 boundary links!
e_out = star_pos[link_idx[((1,1,1,1), 0)]]
e_in  = star_pos[link_idx[((0,1,1,1), 0)]]
coarse_line_sens = R[e_out] + R[e_in]
print(f"  Exact flat H_ss_exact eigenvalues: {np.round(np.linalg.eigvalsh(H_ss_exact), 4)}")
print(f"  Per-link L1 boundary sensitivity (beta->infty): min={row_l1.min():.4f}, max={row_l1.max():.4f} (need < 1 for Dobrushin!)")
print(f"  Gauge-invariant 2-link coarse line L1 sensitivity: {np.sum(np.abs(coarse_line_sens)):.4f} (2-link scale => Dobrushin needs < 2.0!)")
print(f"  L2 spectral norm ||R||_op = {np.linalg.svd(R, compute_uv=False)[0]:.4f}")
print(f"  Total elapsed: {time.time()-t0:.1f}s")
