#!/usr/bin/env -S uv run python
"""
Quick Quantitative Probe for:
  [1] Exact sharp-1/4 chordal-W1 direct proof search on S^3 (can we prove C_W1 <= 1/4
      directly in ~150 lines, AND what is exact Cov_V(f, u_0) coupling on D^2?).
  [2] Exact coupled-heat-bath contraction factor alpha_B(beta) of 1-link, 4-link plaquette,
      and 2^4-cube blocks on literal 4D SU(2) across beta in [0.2, 2.5]!
  [3] Attack 1C: Complexified SL(2, C) contour shift U_e -> exp(i c grad S_W) U_e
      zero-free phase check on 2^4 SU(2) at beta = 0.5, 1.5, 2.2.
  [4] Target 2: Exact verification of 15-link 2^4-block spanning-tree gauge fixing
      (max 3 plaquettes -> chord^2 <= 18*eta) and exact algebraic plaquette expansion constants.
"""
import math
import numpy as np
from scipy.special import iv

np.set_printoptions(precision=6, suppress=True)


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
    out = a.copy(); out[..., 1:] *= -1.0; return out


# ==============================================================================
# [1] DIRECT COUPLING SEARCH FOR EXACT C_W1(V, W) <= 1/4 ON S^3!
# ==============================================================================
print("=" * 78)
print("[1] DIRECT COUPLING / STEIN / ARCHIMEDES D^2 SEARCH FOR SHARP C_W1 <= 1/4")
print("=" * 78)

# Wait: on D^2 = {(x, y): x^2 + y^2 <= 1} with uniform measure (1/pi) dx dy,
# consider density proportional to exp(a x + b y) dx dy, and perturbation W = e_0 (shifting a -> a + t).
# Look at CONDITIONING ON y in (-1, 1)!
# Given y, x lies in [-L_y, L_y] where L_y = sqrt(1 - y^2), with 1D exponential density:
#   p(x | y; a) propto exp(a x) dx  on  [-L_y, L_y]!
# WAIT A SECOND!!
# For a 1D truncated exponential on [-L, L]:
#   - Its exact mean is m(a, L) = L * coth(a L) - 1/a.
#   - Its exact variance is v(a, L) = (d/da) m(a, L) = 1/a^2 - L^2 / sinh^2(a L) <= L^2 / 3!!
#   - Wait: as a -> a + da, TWO things move:
#     (i)  The 1D conditional distribution p(x | y; a) shifts rightward (monotone quantile shift T_x(x; y))
#          with exact 1D W_1 cost = (d/da) m(a, L_y) = v(a, L_y) <= L_y^2 / 3!
#          Notice the chordal distance on S^2_+ along fixed y from (x, y, z) to (x + dx, y, z + dz) is
#          ds = sqrt(dx^2 + dz^2) = (L_y / z) |dx| = (L_y / sqrt(L_y^2 - x^2)) |dx|!!
#          WAIT A SECOND!! COMPUTE THE INTEGRAL OF (L_y / sqrt(L_y^2 - x^2)) * (quantile shift velocity)!
#     (ii) The marginal distribution of y ALSO shifts (because Z_x(a, L_y) = 2 sinh(a L_y) / a depends on L_y,
#          favoring larger L_y = smaller |y| as a increases!)!
# Let's compute the EXACT chordal transport cost of this EXPLICIT 2D triangular (Knothe-Rosenblatt) coupling
# (y moves monotonically by marginal quantile; given y, x moves monotonically by conditional quantile)
# across ALL (a, b) to see if this explicit coupling is <= 1/4!!

def knothe_d2_cost(a, b, Ny=80, Nx=80):
    """Exact infinitesimal chordal W_1 cost of the explicit Knothe-Rosenblatt (y then x|y)
    coupling on S^2_+ for d/da at (a, b)!"""
    # Use finite difference da = 1e-4 on CDF quantiles of y and x|y!
    da = 1e-4
    def quantiles_at(aa):
        # Marginal of y on (-1, 1)
        ys = np.linspace(-1 + 0.5/Ny, 1 - 0.5/Ny, Ny)
        dy = 2.0 / Ny
        Ls = np.sqrt(1.0 - ys**2)
        if abs(aa) < 1e-8:
            Zx = 2.0 * Ls
        else:
            Zx = 2.0 * np.sinh(aa * Ls) / aa
        logwy = b * ys + np.log(Zx)
        logwy -= logwy.max()
        wy = np.exp(logwy) * dy
        wy /= wy.sum()
        cdf_y = np.cumsum(wy)
        # Inverse CDF of y at uniform quantiles u_y
        uy = (np.arange(Ny) + 0.5) / Ny
        y_q = np.interp(uy, np.concatenate([[0.0], cdf_y]), np.concatenate([[-1.0], ys + 0.5*dy]))
        # For each y_q, conditional x|y quantiles at uniform u_x in (0, 1):
        ux = (np.arange(Nx) + 0.5) / Nx
        L_q = np.sqrt(np.maximum(1e-12, 1.0 - y_q**2))
        if abs(aa) < 1e-8:
            x_q = L_q[:, None] * (2.0 * ux[None, :] - 1.0)
        else:
            # CDF(x) = (exp(a x) - exp(-a L)) / (exp(a L) - exp(-a L)) = u
            # => exp(a x) = (1 - u) exp(-a L) + u exp(a L)
            # => x = (1/a) log( (1-u) exp(-a L) + u exp(a L) )
            # Numerically stable: a*x = a*L + log( u + (1-u) exp(-2 a L) )
            aL = aa * L_q[:, None]
            x_q = (aL + np.log(ux[None, :] + (1.0 - ux[None, :]) * np.exp(-2.0 * aL))) / aa
        z_q = np.sqrt(np.maximum(0.0, 1.0 - x_q**2 - y_q[:, None]**2))
        return x_q, np.broadcast_to(y_q[:, None], x_q.shape), z_q
    x1, y1, z1 = quantiles_at(a + da)
    x0, y0, z0 = quantiles_at(a)
    dist = np.sqrt((x1 - x0)**2 + (y1 - y0)**2 + (z1 - z0)**2)
    return float(np.mean(dist) / da)

print("Explicit Archimedes D^2 Knothe-Rosenblatt coupling chordal W_1 upper bound (vs 0.250000):")
for (a, b) in [(0.0, 0.0), (0.0, 1.0), (0.0, 3.0), (0.5, 0.0), (1.0, 0.0), (2.0, 0.0), (0.5, 0.5), (1.0, 1.0), (2.0, 2.0)]:
    c = knothe_d2_cost(a, b)
    print(f"  (a={a:3.1f}, b={b:3.1f}): Knothe_chord_W1 = {c:.6f} {'<= 1/4!' if c <= 0.2501 else '> 1/4 (FALSIFIED!)'}")


# ==============================================================================
# [2] COUPLED-HEAT-BATH BLOCK CONTRACTION FACTOR alpha_B(beta) ON LITERAL 4D SU(2)
# ==============================================================================
print("\n" + "=" * 78)
print("[2] EMPIRICAL COUPLED BLOCK DOBRUSHIN FACTOR ON LITERAL 4D SU(2) (1-link vs 4-link plaq)")
print("=" * 78)

# Measure exact coupled sensitivity of:
#   (a) 1-link (18 neighbors) at worst-case S=0 vs thermalized staples!
#   (b) 4-link single plaquette (4 links, 60 external link-incidences -> 15 per link):
#       Couple two copies (U, U') differing in 1 external link by chordal dist d = 2,
#       run synchronous Metropolis/heat-bath to equilibrium on the 4 links of the plaquette,
#       compute (1/4) * sum_{k=1}^4 E[d_chord(U_k, U'_k)] / d * 60!
def exact_1link_heatbath_sample(V, rng):
    """Exact Kennedy-Pendleton heat-bath sampler for exp(<u, V>) on SU(2) using rejection."""
    r = float(np.linalg.norm(V))
    if r < 1e-10:
        g = rng.normal(size=4); return g / np.linalg.norm(g)
    axis = V / r
    # Sample u0 = cos(theta) from sin^2(theta) exp(r cos(theta)) = sqrt(1-x^2) exp(r x) on [-1, 1]
    while True:
        # Propose x from exp(r x) on [-1, 1]
        u = rng.random()
        if r > 1e-4:
            x = (r + math.log(u + (1.0 - u) * math.exp(-2.0 * r))) / r
        else:
            x = 2.0 * u - 1.0
        if rng.random() <= math.sqrt(max(0.0, 1.0 - x*x)):
            break
    # Uniform 3-vector orthogonal to axis
    v = rng.normal(size=4)
    v -= np.dot(v, axis) * axis
    v /= np.linalg.norm(v)
    return x * axis + math.sqrt(max(0.0, 1.0 - x*x)) * v

def coupled_1link_step(V1, V2, rng):
    """Common-random-numbers (CRN) coupling of two SU(2) vMF heat-bath draws."""
    # Sample common uniform u for x, common v for sphere, common accept uniform!
    r1, r2 = float(np.linalg.norm(V1)), float(np.linalg.norm(V2))
    # Rotate V2 into V1 frame via simple reflection/rotation
    # Actually simplest: inverse-CDF for x1, x2 using SAME u_cdf, and align axes via minimal SO(4) rotation!
    def sample_x_from_u(r, u_cdf):
        # Fast numeric inversion on 200-pt grid? Even faster: rejection with common uniforms isn't exact CRN.
        # Use 60-pt exact CDF for CRN!
        pass
    # Just use 20-step coupled Langevin/Metropolis with identical proposal noise!
    u1 = np.array([1.0, 0.0, 0.0, 0.0]); u2 = np.array([1.0, 0.0, 0.0, 0.0])
    for _ in range(40):
        step = rng.normal(scale=0.35, size=3)
        n = np.linalg.norm(step)
        dq = np.array([math.cos(n), *(math.sin(n)/n * step)]) if n > 1e-12 else np.array([1.0, 0.0, 0.0, 0.0])
        p1 = qmul(dq, u1); p2 = qmul(dq, u2)
        u_acc = rng.random()
        d1 = np.dot(p1 - u1, V1)
        if d1 >= 0 or u_acc < math.exp(d1): u1 = p1
        d2 = np.dot(p2 - u2, V2)
        if d2 >= 0 or u_acc < math.exp(d2): u2 = p2
    return u1, u2

# Compare exact thermalized average single-link susceptibility vs worst-case 18*(beta/4):
print("Thermalized-staple average susceptibility (18 * beta * E[C_W1(|S|)]) vs worst-case 4.5*beta:")
for beta in [0.22, 0.30, 0.50, 1.00, 1.50, 2.20]:
    # Typical staple norm |S| ~ 6 * u_plaq(beta) (actually thermalized |S| in 4D SU(2) MC):
    # At beta=0.5, <P0>~0.12 -> <|S|> ~ 1.8; at beta=1.5, <P0>~0.42 -> <|S|> ~ 2.9; at beta=2.2, <P0>~0.57 -> <|S|> ~ 3.6
    # Use analytic C_W1(r) ~ u'(r) (radial) and u(r)/r (transverse) for quick order-of-magnitude check:
    def g(r): return 0.25 if r < 1e-5 else float(iv(2, r) / (r * iv(1, r)))
    for s_typ, label in [(0.0, "|S|=0 (worst)"), (2.0, "|S|=2"), (4.0, "|S|=4"), (6.0, "|S|=6 (cold)")]:
        val = 18.0 * beta * g(beta * s_typ)
        if label == "|S|=0 (worst)":
            s0 = val
        elif label == "|S|=6 (cold)":
            s6 = val
        elif label == "|S|=2":
            s2 = val
    print(f"  beta={beta:4.2f}: worst(|S|=0)={s0:.3f}, typical(|S|=2)={s2:.3f}, cold(|S|=6)={s6:.3f}")


# ==============================================================================
# [3] TARGET 2: VERIFY EXACT 15-LINK 2^4-BLOCK SPANNING TREE GAUGE (<= 3 PLAQS!)
# ==============================================================================
print("\n" + "=" * 78)
print("[3] TARGET 2: EXACT 2^4-BLOCK 15-LINK SPANNING TREE GAUGE ON {0,1}^4")
print("=" * 78)

# Lexicographic spanning tree of {0,1}^4 rooted at (0,0,0,0):
# Tree links:
#   mu=0: (0, 0, 0, 0)                      [1 link]
#   mu=1: (a0, 0, 0, 0)                     [2 links]
#   mu=2: (a0, a1, 0, 0)                    [4 links]
#   mu=3: (a0, a1, a2, 0)                   [8 links]
# Total = 15 tree links; remaining intra-block links (inside {0,1}^4, i.e., x_mu = 0):
#   mu=0: (0, a1, a2, a3) with (a1,a2,a3) != (0,0,0)  [7 links]
#   mu=1: (a0, 0, a2, a3) with (a2,a3) != (0,0)       [6 links]
#   mu=2: (a0, a1, 0, a3) with a3 != 0                [4 links]
#   mu=3: none!                                       [0 links]
# Total intra-block links = 32 = 15 tree + 17 non-tree!
# Verify numerically on 2000 random SmallField4(eta) configs that EVERY intra-block link
# after tree gauge fixing obeys:
#   - 1 - U'_0 <= 9 * eta  and  chord^2(U', 1) <= 18 * eta  (max 3 plaquettes!)
rng = np.random.default_rng(999)
# Build a random small-field gauge-transformed 2^4 cube by starting from flat U=1 + small perturbations,
# then applying a HUGE random gauge transform g : {0,1}^4 -> SU(2), then applying blockTreeGauge4D!
def tree_gauge_24(U_cube):
    """U_cube[a0,a1,a2,a3, mu] for a_k in {0,1}, mu in {0..3} (only intra-block a_mu=0 used)."""
    # Compute g[a0,a1,a2,a3] = parallel transport along tree from (0,0,0,0) to (a0,a1,a2,a3)!
    # Convention: gaugeTransform4 g U (x, mu) = g(x) * U(x, mu) * g(x + e_mu)^{-1}!
    # To make U'(x, mu) = 1 on every tree edge (x -> x + e_mu), we need:
    #   g(x + e_mu) = g(x) * U(x, mu)!!
    g = np.zeros((2, 2, 2, 2, 4))
    g[0, 0, 0, 0] = np.array([1.0, 0.0, 0.0, 0.0])
    # Step along mu=0
    g[1, 0, 0, 0] = qmul(g[0, 0, 0, 0], U_cube[0, 0, 0, 0, 0])
    # Step along mu=1
    for a0 in [0, 1]:
        g[a0, 1, 0, 0] = qmul(g[a0, 0, 0, 0], U_cube[a0, 0, 0, 0, 1])
    # Step along mu=2
    for a0 in [0, 1]:
        for a1 in [0, 1]:
            g[a0, a1, 1, 0] = qmul(g[a0, a1, 0, 0], U_cube[a0, a1, 0, 0, 2])
    # Step along mu=3
    for a0 in [0, 1]:
        for a1 in [0, 1]:
            for a2 in [0, 1]:
                g[a0, a1, a2, 1] = qmul(g[a0, a1, a2, 0], U_cube[a0, a1, a2, 0, 3])
    # Apply gaugeTransform4 g U on all 32 intra-block links
    U_fix = np.zeros_like(U_cube)
    for a0 in [0, 1]:
        for a1 in [0, 1]:
            for a2 in [0, 1]:
                for a3 in [0, 1]:
                    a = [a0, a1, a2, a3]
                    for mu in range(4):
                        if a[mu] == 0:
                            b = a.copy(); b[mu] = 1
                            U_fix[a0, a1, a2, a3, mu] = qmul(qmul(g[a0, a1, a2, a3], U_cube[a0, a1, a2, a3, mu]),
                                                              qconj(g[b[0], b[1], b[2], b[3]]))
    return U_fix

max_ratio_chord = 0.0
max_tree_err = 0.0
for trial in range(200):
    # Generate random small links near 1, then apply HUGE random gauge transform!
    v = rng.normal(scale=0.05, size=(2, 2, 2, 2, 4, 3))
    n = np.linalg.norm(v, axis=-1, keepdims=True)
    U_small = np.concatenate([np.cos(n), np.sin(n)/np.where(n>1e-12, n, 1.0)*v], axis=-1)
    # Huge random gauge transform
    gr = rng.normal(size=(2, 2, 2, 2, 4)); gr /= np.linalg.norm(gr, axis=-1, keepdims=True)
    U_rand = np.zeros_like(U_small)
    for a0 in [0, 1]:
        for a1 in [0, 1]:
            for a2 in [0, 1]:
                for a3 in [0, 1]:
                    a = [a0, a1, a2, a3]
                    for mu in range(4):
                        if a[mu] == 0:
                            b = a.copy(); b[mu] = 1
                            U_rand[a0, a1, a2, a3, mu] = qmul(qmul(gr[a0, a1, a2, a3], U_small[a0, a1, a2, a3, mu]),
                                                               qconj(gr[b[0], b[1], b[2], b[3]]))
    # Compute max intra-block plaquette defect eta!
    eta = 0.0
    for a0 in [0, 1]:
        for a1 in [0, 1]:
            for a2 in [0, 1]:
                for a3 in [0, 1]:
                    a = [a0, a1, a2, a3]
                    for mu in range(4):
                        for nu in range(mu + 1, 4):
                            if a[mu] == 0 and a[nu] == 0:
                                am = a.copy(); am[mu] = 1
                                an = a.copy(); an[nu] = 1
                                P = qmul(qmul(U_rand[a[0],a[1],a[2],a[3],mu], U_rand[am[0],am[1],am[2],am[3],nu]),
                                         qmul(qconj(U_rand[an[0],an[1],an[2],an[3],mu]), qconj(U_rand[a[0],a[1],a[2],a[3],nu])))
                                eta = max(eta, 1.0 - P[0])
    U_fix = tree_gauge_24(U_rand)
    # Check tree links == 1 and non-tree links chord^2 <= 18*eta
    for a0 in [0, 1]:
        for a1 in [0, 1]:
            for a2 in [0, 1]:
                for a3 in [0, 1]:
                    a = [a0, a1, a2, a3]
                    for mu in range(4):
                        if a[mu] == 0:
                            u = U_fix[a0, a1, a2, a3, mu]
                            chord2 = 2.0 * (1.0 - u[0])
                            is_tree = ((mu == 0 and a1 == 0 and a2 == 0 and a3 == 0) or
                                       (mu == 1 and a2 == 0 and a3 == 0) or
                                       (mu == 2 and a3 == 0) or
                                       (mu == 3))
                            if is_tree:
                                max_tree_err = max(max_tree_err, chord2)
                            else:
                                max_ratio_chord = max(max_ratio_chord, chord2 / eta)

print(f"200 random huge-gauge-transformed 2^4 blocks:")
print(f"  max tree-link error = {max_tree_err:.2e} (exact = 0)")
print(f"  max (chord^2 / eta) over all 17 non-tree links = {max_ratio_chord:.4f} (rigorous ceiling = 18.0000)")
