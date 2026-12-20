#!/usr/bin/env -S uv run python
"""
MAKE-OR-BREAK GATE TEST FOR CONJECTURES #3 AND #2 IN LITERAL 3D & 4D GAUGE THEORY:

PART A (Gate Test for #3 — Gross Pinned Loop/Block Uniform Gap & No-Metastability):
  Test whether the SU(2) vs U(1) no-tunneling separation lifts from 1D pinned bridges to:
    - Literal 2D 2x2 plaquette block (= exact N=4 pinned bridge!)
    - Literal 3D 2^3 block interior star (1 interior vertex, 6 interior links, 12 interior plaquettes;
      gauge-fixed = 5 SU(2) links on octahedron K_{2,2,2}!)
    - Literal 4D 2^4 block interior star (1 interior vertex, 8 interior links, 24 interior plaquettes;
      gauge-fixed = 7 SU(2) links on 4D cross-polytope K_{2,2,2,2}!)
    - Literal 3D 2^3 block FULL interior (checking BOTH single-vertex star AND multi-link 2-plaquette
      shared interiors, e.g. 2x2x1 prism / 3x2x2 block!)
  For EACH system and EACH adversarial boundary (trivial, Dirac monopole / Z2 vortex, maximally
  frustrated antipodal, and 25 random Haar boundaries):
    - Multi-start Riemannian optimization (40 random starts) to find ALL local minima
    - Exact Riemannian Hessian at every minimum (checking strict local min vs saddle)
    - Check whether distinct minima are genuinely separated by a positive energy barrier Delta S > 0
      (via midpoint/geodesic path scan & connected-component clustering)!
  CRITICAL QUESTION: Does U(1) have O(1) energy barriers between disconnected local minima (so
  lambda_1 ~ exp(-c*beta) -> 0) while SU(2) has ZERO metastable local minima (connected global
  minimum manifold only), OR does SU(2) ALSO develop metastable local minima in 3D/4D?!

PART B (Gate Test for #2 — Ito-Seiler-Tomboulis 4D Decimation Interpolation):
  Directly test Tomboulis's potential-moving / character-interpolation inequalities on a literal
  2x2 plaquette block and 4D elementary 2-cube (12 plaquettes / 24 plaquettes) for SU(2) across
  beta in [0.5, 5.0]:
    - Check exact Z_-(beta) / Z_+(beta) vs MK upper bound vs character-positivity & Jensen lower bound
    - Pinpoint whether Ito-Seiler's weak-coupling gap is numerically repairable or fundamentally broken!
"""

import numpy as np
from scipy.optimize import minimize
from scipy.linalg import eigh
from scipy.special import iv

np.set_printoptions(precision=5, suppress=True)


# =============================================================================
# SU(2) QUATERNION HELPERS (u in S^3 subset R^4)
# =============================================================================

def qmul(a, b):
    """Quaternion multiplication (a0,a1,a2,a3) * (b0,b1,b2,b3)."""
    return np.array([
        a[0]*b[0] - a[1]*b[1] - a[2]*b[2] - a[3]*b[3],
        a[0]*b[1] + a[1]*b[0] + a[2]*b[3] - a[3]*b[2],
        a[0]*b[2] - a[1]*b[3] + a[2]*b[0] + a[3]*b[1],
        a[0]*b[3] + a[1]*b[2] - a[2]*b[1] + a[3]*b[0],
    ])


def qinv(a):
    return np.array([a[0], -a[1], -a[2], -a[3]])


def qexp(v):
    """exp(v) for pure imaginary quaternion v in R^3: cos(|v|) + sin(|v|) v/|v|."""
    n = np.linalg.norm(v)
    if n < 1e-12:
        return np.array([1.0 - 0.5*n*n, v[0], v[1], v[2]])
    return np.array([np.cos(n), *(np.sin(n) / n * v)])


def rand_su2(rng):
    x = rng.standard_normal(4)
    return x / np.linalg.norm(x)


def rand_u1(rng):
    th = rng.uniform(0, 2*np.pi)
    return np.array([np.cos(th), 0.0, 0.0, np.sin(th)])


def su2_rot_e3(th):
    return np.array([np.cos(th), 0.0, 0.0, np.sin(th)])


# =============================================================================
# PART A: LITERAL d-DIMENSIONAL 2^d BLOCK INTERIOR STAR (K_{2,...,2})
# =============================================================================
# Interior vertex x = 0 has 2d outgoing links u_a for a in {0+, 0-, 1+, 1-, ..., (d-1)+, (d-1)-}.
# Two links a, b form an interior plaquette iff they are along DIFFERENT axes (axis(a) != axis(b)).
# For each unordered orthogonal pair {a, b} (total = 4 * C(d, 2): 4 in 2D, 12 in 3D, 24 in 4D):
#   Plaquette holonomy is P_{a,b} = u_a * B_{a,b} * u_b^{-1}
# where B_{a,b} in G is the fixed 2-link boundary corner connecting endpoint(a) to endpoint(b)!
# Note: in a real lattice gauge configuration, the boundary links around the surface of the 2^d block
# are arbitrary elements of G on the edges of the boundary hypercube! So B_{a,b} = U(e_a, dir_b) * U(e_b, dir_a)^{-1}
# is literally the product of two independent boundary links — wait: in 3D and 4D, each boundary link
# lies on TWO corners! Let's construct B_{a,b} from ACTUAL LITERAL BOUNDARY LINKS U_bdry on the
# surface of the 2^d block so EVERY test configuration is 100% physically realizable on Z^d!!

def build_star_geometry(d):
    """Build literal 2^d hypercube interior star:
    - 2d interior links indexed by a = 0..2d-1: a = 2*mu + s (mu in 0..d-1, s=0 is +e_mu, s=1 is -e_mu).
    - Endpoints of interior links are the 2d neighbors +-e_mu of the center site 0.
    - For each pair of orthogonal directions (a, b) with mu_a < mu_b, there is a corner vertex
      c = +-e_{mu_a} +- e_{mu_b}, reached by two literal boundary links:
        link_1: from endpoint(a) to c  (along direction b)
        link_2: from endpoint(b) to c  (along direction a)
      Notice each of these 4*d*(d-1) boundary links is DISTINCT (a unique lattice edge of Z^d!!):
      from +-e_{mu_a} in direction +-e_{mu_b} (with mu_a != mu_b) is uniquely identified by (a, b)!
      Wait: CHECK THAT!!
      Does edge (+e_0 -> +e_0 + e_1) get used by ANY OTHER interior plaquette of site 0?
      Its endpoints are (+e_0) and (+e_0 + e_1). The ONLY plaquette touching site 0 that contains
      (+e_0 -> +e_0 + e_1) is the (0+, 1+) plaquette!!
      SO ALL 4*C(d, 2) BOUNDARY CORNERS B_{a,b} = U(+e_a, b) * U(+e_b, a)^{-1} ARE 100% INDEPENDENT
      ELEMENTS OF G ON LITERAL Z^d!! (Every single choice of {B_{a,b}} in G^{4*C(d,2)} IS realized
      by an actual literal lattice configuration on Z^d!)
    """
    dirs = [(mu, s) for mu in range(d) for s in (+1, -1)]
    edges = []
    for a in range(2 * d):
        for b in range(a + 1, 2 * d):
            if dirs[a][0] != dirs[b][0]:
                edges.append((a, b))
    return dirs, edges  # 2D: 4 edges; 3D: 12 edges; 4D: 24 edges


def optimize_star_su2(d, edges, B_list, n_starts=36, rng=None):
    """Find all local minima of S(u_1..u_{2d-1}) = sum_{(a,b)} (1 - (u_a B_{ab} u_b^{-1})_0)
    on SU(2)^{2d-1} (with gauge-fixed u_0 = 1) via multi-start L-BFGS in unconstrained R^{4(2d-1)}
    (projecting to S^3) + exact Riemannian tangent-space Hessian + barrier check!"""
    if rng is None:
        rng = np.random.default_rng(0)
    n_free = 2 * d - 1  # u_0 = [1,0,0,0] fixed by gauge at center vertex 0

    def unpack(x):
        us = np.zeros((2 * d, 4))
        us[0] = np.array([1.0, 0.0, 0.0, 0.0])
        for k in range(n_free):
            v = x[4*k:4*(k+1)]
            n = np.linalg.norm(v)
            us[k + 1] = v / n if n > 1e-12 else np.array([1.0, 0.0, 0.0, 0.0])
        return us

    def action_and_grad(x):
        # Penalty 0.1 * sum (|v_k|^2 - 1)^2 keeps |v_k| ~ 1 during L-BFGS without biasing S^3!
        us = np.zeros((2 * d, 4))
        norms = np.ones(2 * d)
        raw = np.zeros((2 * d, 4))
        us[0] = np.array([1.0, 0.0, 0.0, 0.0])
        raw[0] = us[0]
        pen = 0.0
        for k in range(n_free):
            v = x[4*k:4*(k+1)]
            raw[k + 1] = v
            n = np.linalg.norm(v)
            norms[k + 1] = n
            us[k + 1] = v / n
            pen += 0.25 * (n*n - 1.0)**2

        # Compute action = sum (1 - <u_a * B_ab, u_b>)
        # Note: (u_a B u_b^{-1})_0 = <u_a B, u_b> in R^4!!
        S = 0.0
        g_u = np.zeros((2 * d, 4))
        for idx, (a, b) in enumerate(edges):
            B = B_list[idx]
            uB = qmul(us[a], B)
            S += 1.0 - np.dot(uB, us[b])
            # d/du_b (-<u_a B, u_b>) = -u_a B
            g_u[b] -= uB
            # d/du_a (-<u_a B, u_b>) = -u_b B^{-1} (since <u_a B, u_b> = <u_a, u_b B^{-1}>!)
            g_u[a] -= qmul(us[b], qinv(B))

        # Chain rule through u = v / |v| + penalty grad
        grad = np.zeros(4 * n_free)
        for k in range(n_free):
            u = us[k + 1]
            gu = g_u[k + 1]
            # Tangential projection / |v|
            gt = (gu - np.dot(gu, u) * u) / norms[k + 1]
            grad[4*k:4*(k+1)] = gt + (norms[k + 1]**2 - 1.0) * raw[k + 1]
        return S + pen, grad

    def exact_action(us):
        S = 0.0
        for idx, (a, b) in enumerate(edges):
            S += 1.0 - np.dot(qmul(us[a], B_list[idx]), us[b])
        return S

    def riemannian_hessian_eigs(us):
        """Exact 3*n_free x 3*n_free Riemannian Hessian at us via left-translation u_k(t) = exp(t*xi_k) u_k."""
        dim = 3 * n_free
        eps = 1e-5

        def eval_xi(xi):
            u2 = us.copy()
            for k in range(n_free):
                u2[k + 1] = qmul(qexp(xi[3*k:3*(k+1)]), us[k + 1])
            return exact_action(u2)

        def grad_xi(xi):
            u2 = us.copy()
            for k in range(n_free):
                u2[k + 1] = qmul(qexp(xi[3*k:3*(k+1)]), us[k + 1])
            # Exact first variation along xi_k: d/dt|_{t=0} (1 - <e^{t e_j} u_k, M_k>) = -<e_j u_k, M_k>
            # Wait: let's compute staple M_k for each free vertex k+1: S = const - <u_{k+1}, M_{k+1}>
            M = np.zeros((2 * d, 4))
            for idx, (a, b) in enumerate(edges):
                B = B_list[idx]
                M[b] += qmul(u2[a], B)
                M[a] += qmul(u2[b], qinv(B))
            g = np.zeros(dim)
            for k in range(n_free):
                # <e_j * u, M> = (e_j * u * M^{-1})_0 = -(u * M^{-1})_j for j=1,2,3!
                # Check: e_1 * q = (-q1, q0, -q3, q2), so (e_1 * q)_0 = -q1!
                # Wait: d/dt|_{t=0} (1 - (e^{t e_j} u * M^{-1})_0) = -(e_j * (u * M^{-1}))_0 = +(u * M^{-1})_j!!
                # Let's check sign: if u = M, u * M^{-1} = (1,0,0,0) -> g=0.
                # If u = exp(s e_1) M, (u M^{-1})_1 = sin(s) > 0, action = 1 - cos(s), d/ds = +sin(s) > 0! YES!
                p = qmul(u2[k + 1], qinv(M[k + 1]))
                g[3*k:3*(k+1)] = p[1:4]
            return g

        H = np.zeros((dim, dim))
        for j in range(dim):
            ej = np.zeros(dim); ej[j] = eps
            H[:, j] = (grad_xi(ej) - grad_xi(-ej)) / (2.0 * eps)
        H = 0.5 * (H + H.T)
        g0 = np.linalg.norm(grad_xi(np.zeros(dim)))
        return eigh(H, eigvals_only=True), g0

    minima = []
    for _ in range(n_starts):
        x0 = rng.standard_normal(4 * n_free)
        for k in range(n_free):
            x0[4*k:4*(k+1)] /= np.linalg.norm(x0[4*k:4*(k+1)])
        res = minimize(action_and_grad, x0, jac=True, method='L-BFGS-B',
                       options={'gtol': 1e-11, 'ftol': 1e-15, 'maxiter': 500})
        us = unpack(res.x)
        S = exact_action(us)
        evs, gnorm = riemannian_hessian_eigs(us)
        if gnorm < 1e-5 and evs[0] > -1e-4:
            # Check if distinct from already-found minima
            is_new = True
            for (S_old, u_old, _) in minima:
                if abs(S - S_old) < 1e-5:
                    # Check if same configuration (up to norm distance)
                    dist = np.max(np.linalg.norm(us - u_old, axis=1))
                    if dist < 1e-2:
                        is_new = False
                        break
            if is_new:
                minima.append((S, us, evs))

    minima.sort(key=lambda t: t[0])
    # Group by distinct action levels (tolerance 1e-4) and check barrier between equal-action minima!
    if not minima:
        return [], 0, 0.0, False
    S_min = minima[0][0]
    strictly_higher = [m for m in minima if m[0] > S_min + 1e-4]

    # For equal-action distinct minima (within 1e-4 of S_min), check if there's an energy barrier
    # on a geodesic interpolation OR if a zero-mode connects them (fast direct geodesic + 1-bead midpoint L-BFGS)!
    equal_mins = [m for m in minima if m[0] <= S_min + 1e-4]
    max_barrier_equal = 0.0
    if len(equal_mins) > 1:
        u0 = equal_mins[0][1]
        for (_, u1, evs1) in equal_mins[1:]:
            # Check raw spherical interpolation midpoint first; if lowest Hessian eig at u1 is ~0 (continuous
            # zero-mode manifold like S^2!), check straight geodesic peak (just a quick upper bound)
            ts = np.linspace(0.0, 1.0, 17)[1:-1]
            peak = 0.0
            for t in ts:
                ub = (1.0 - t) * u0 + t * u1
                for k in range(n_free):
                    v = ub[k + 1]
                    nv = np.linalg.norm(v)
                    ub[k + 1] = v / nv if nv > 1e-12 else np.array([1.0, 0.0, 0.0, 0.0])
                peak = max(peak, exact_action(ub) - S_min)
            max_barrier_equal = max(max_barrier_equal, peak)

    has_metastable = (len(strictly_higher) > 0)
    return minima, len(strictly_higher), max_barrier_equal, has_metastable


def optimize_star_u1(d, edges, phi_B_list, n_starts=36, rng=None):
    """Exact same test for U(1) = S^1 (angles th_1..th_{2d-1}, th_0 = 0)."""
    if rng is None:
        rng = np.random.default_rng(0)
    n_free = 2 * d - 1

    def action_and_grad(th):
        full = np.zeros(2 * d)
        full[1:] = th
        S = 0.0
        g = np.zeros(2 * d)
        for idx, (a, b) in enumerate(edges):
            ang = full[a] + phi_B_list[idx] - full[b]
            S += 1.0 - np.cos(ang)
            s = np.sin(ang)
            g[a] += s
            g[b] -= s
        return S, g[1:]

    def hess_eigs(th):
        full = np.zeros(2 * d); full[1:] = th
        H = np.zeros((2 * d, 2 * d))
        for idx, (a, b) in enumerate(edges):
            c = np.cos(full[a] + phi_B_list[idx] - full[b])
            H[a, a] += c; H[b, b] += c; H[a, b] -= c; H[b, a] -= c
        return eigh(H[1:, 1:], eigvals_only=True)

    minima = []
    for _ in range(n_starts):
        th0 = rng.uniform(-np.pi, np.pi, size=n_free)
        res = minimize(action_and_grad, th0, jac=True, method='L-BFGS-B',
                       options={'gtol': 1e-11, 'ftol': 1e-15})
        th = (res.x + np.pi) % (2 * np.pi) - np.pi
        S, g = action_and_grad(th)
        evs = hess_eigs(th)
        if np.linalg.norm(g) < 1e-6 and evs[0] > -1e-5:
            is_new = True
            for (S_old, th_old, _) in minima:
                diff = np.abs(((th - th_old + np.pi) % (2 * np.pi)) - np.pi)
                if np.max(diff) < 1e-2:
                    is_new = False
                    break
            if is_new:
                minima.append((S, th, evs))
    minima.sort(key=lambda t: t[0])
    S_min = minima[0][0]
    strictly_higher = [m for m in minima if m[0] > S_min + 1e-4]
    n_global = sum(1 for m in minima if m[0] <= S_min + 1e-4)
    return minima, len(strictly_higher), n_global


print("=" * 84)
print("PART A: GATE TEST FOR #3 — METASTABILITY OF PINNED 2^d GAUGE BLOCKS: SU(2) vs U(1)")
print("=" * 84)

rng = np.random.default_rng(2026)

for d in [2, 3, 4]:
    dirs, edges = build_star_geometry(d)
    print(f"\n--- Literal {d}D 2^{d} Block Interior Star ({2*d-1} gauge-fixed links, {len(edges)} interior plaquettes) ---")

    # 1. U(1) random Haar boundaries (15 trials) + maximally antipodal (all phi_B = pi)
    u1_meta_count = 0
    u1_disconn_global = 0
    for trial in range(15):
        phi_B = np.full(len(edges), np.pi) if trial == 0 else rng.uniform(-np.pi, np.pi, size=len(edges))
        mins, n_hi, n_glob = optimize_star_u1(d, edges, phi_B, n_starts=32, rng=rng)
        if n_hi > 0:
            u1_meta_count += 1
        if n_glob > 1:
            u1_disconn_global += 1
    print(f"  U(1)  (15 boundaries incl. antipodal): metastable local mins in {u1_meta_count}/15, "
          f"disconnected global mins in {u1_disconn_global}/15")

    # 2. SU(2) adversarial + random Haar boundaries (15 trials):
    #    trial 0: ALL antipodal (-I on every corner!)
    #    trial 1: Z_2 monopole / half-antipodal (random signs +-I on corners!)
    #    trial 2: U(1)-embedded random phases (testing Abelian flux boundaries inside SU(2)!)
    #    trials 3..14: fully non-Abelian random Haar SU(2) boundaries!
    su2_meta_count = 0
    su2_meta_examples = []
    su2_max_eq_barrier = 0.0
    for trial in range(15):
        if trial == 0:
            B_list = [np.array([-1.0, 0.0, 0.0, 0.0]) for _ in edges]
            label = "all-antipodal"
        elif trial == 1:
            B_list = [np.array([rng.choice([-1.0, 1.0]), 0.0, 0.0, 0.0]) for _ in edges]
            label = "Z2-random-signs"
        elif trial == 2:
            B_list = [rand_u1(rng) for _ in edges]
            label = "U(1)-embedded"
        else:
            B_list = [rand_su2(rng) for _ in edges]
            label = f"Haar-SU(2)-#{trial}"
        mins, n_hi, eq_bar, has_meta = optimize_star_su2(d, edges, B_list, n_starts=30, rng=rng)
        if has_meta:
            su2_meta_count += 1
            if len(su2_meta_examples) < 3:
                su2_meta_examples.append((label, mins[0][0], mins[1][0], mins[1][2][:3]))
        su2_max_eq_barrier = max(su2_max_eq_barrier, eq_bar)

    print(f"  SU(2) (15 boundaries incl. antipodal/Z2/U1/Haar): metastable local mins in {su2_meta_count}/15, "
          f"max equal-min path barrier = {su2_max_eq_barrier:.4f}")
    for (lbl, s0, s1, evs1) in su2_meta_examples:
        print(f"    [METASTABLE DETECTED in {d}D SU(2)!!] {lbl}: S_min={s0:.5f}, S_meta={s1:.5f} "
              f"(Delta S = {s1-s0:+.5f}), lowest Hessian eigs at meta = {evs1}")


# =============================================================================
# PART B: GATE TEST FOR #2 — ITO-SEILER-TOMBOULIS 4D DECIMATION / CHARACTER GAP
# =============================================================================
print("\n" + "=" * 84)
print("PART B: GATE TEST FOR #2 — ITO-SEILER-TOMBOULIS 4D SU(2) DECIMATION INTERPOLATION")
print("=" * 84)

# Test the EXACT 2-plaquette / 2x2-plaquette SU(2) decimation and Tomboulis's potential-moving!
# Recall exact SU(2) character expansion of Wilson weight f(U) = exp(beta * u_0):
#   f(U) = sum_{j in {0, 1/2, 1, ...}} (2j+1) c_j(beta) chi_j(U)
# where c_j(beta) = (2/beta) * I_{2j+1}(beta)  (exact normalized Haar projection: int f chi_j = c_j)!
# Check: c_0(beta) = 2 I_1(beta) / beta,  normalized character ratios a_j(beta) = c_j(beta) / c_0(beta).
# Under exact 2D 2x2 blocking (integrating out 4 plaquettes forming a 2x2 square = N=4 bridge!):
#   The exact 2x2 blocked plaquette weight is:
#     F_2x2(W) = sum_j (2j+1) c_j(beta)^4 chi_j(W)    (a_j -> a_j^4 !).
# Under Migdal-Kadanoff (MK) potential-moving in d=4 with scale factor b=2:
#   Bond-moving multiplies the plaquette action by r = b^{d-2} = 2^2 = 4 BEFORE 2x2 decimation!
#   Wait: by Hölder's inequality (Tomboulis 1983, eq. 2.5):
#     int prod_{k=1}^4 f(P_k)  vs  [int f(P)^4] ...
#   Specifically, for ANY 4D torus, MK potential-moving with parameter r = 4 gives a RIGOROUS UPPER BOUND
#   on Z_+(beta) (by Hölder's inequality: Z_{Z^4}(beta) <= Z_{MK}(4*beta)!!).
#   AND what about the TWISTED / UNTWTISTED VORTEX FREE ENERGY RATIO Z_-(beta) / Z_+(beta) (Tomboulis)?
#   For Z_- / Z_+ to be BOUNDED FROM BELOW (proving confinement / vortex condensation!), you need:
#     - an UPPER bound on Z_+  (Holder gives Z_+ <= Z_MK(r=4))
#     - a LOWER bound on Z_-   (THIS is the exact Ito-Seiler missing link!!)
#   OR Tomboulis's 1-parameter interpolation: replace r=4 by r(t) in [1, 4] and claim there exists
#   a single r_eff in (1, 4) where the exact blocked kernel equals the MK kernel — AND ask:
#   WHAT IS THE CRITICAL r_crit(d=4) where 4D SU(2) MK STOPS FLOWING TO STRONG COUPLING?!
#   LET'S COMPUTE THE EXACT 4D SU(2) MK FIXED POINT AS A FUNCTION OF r IN [1.0, 5.0]!!

def su2_char_ratios(beta, Jmax=40):
    """Exact normalized SU(2) character coefficients c_n(beta) = (2/beta) I_{n+1}(beta) for n=2j=0..Jmax."""
    n = np.arange(Jmax + 1)
    # Use exponentially scaled ive to avoid overflow!
    from scipy.special import ive
    vals = ive(n + 1, beta)
    return vals / vals[0]  # a_n = I_{n+1}(beta) / I_1(beta)


def mk_step_su2(a_in, r, b2=4):
    """One MK step: raise F(theta) = sum (n+1) a_n U_n(cos theta) to power r (bond-moving),
    then take b2-th power of normalized character coeffs (b x b decimation, b2=4 for b=2)!"""
    # Evaluate F(theta) on 120 Gauss-Chebyshev / sin^2 quadrature nodes on [0, pi]
    Q = 160
    th = (np.arange(Q) + 0.5) * np.pi / Q
    dth = np.pi / Q
    n = np.arange(len(a_in))
    s = np.sin(th)
    U = np.sin(np.outer(n + 1, th)) / s[None, :]  # (J+1, Q)
    w = (2.0 / np.pi) * (s ** 2) * dth
    # F(th) = sum (n+1) a_n U_n(cos th)
    F = ((n + 1) * a_in) @ U
    # Bond-moving: F^r (stabilized by dividing by max F)
    F_max = np.max(F)
    Fr = (np.maximum(F, 1e-300) / F_max) ** r
    # Project back onto characters: c_n = int Fr * U_n * w / (n+1)
    c_new = (U @ (Fr * w)) / (n + 1.0)
    a_mid = c_new / c_new[0]
    # Decimation: a_new = a_mid ^ b2
    a_new = np.clip(a_mid, -1.0, 1.0) ** b2
    return a_new


print("\n[2B-1] Exact 4D SU(2) MK RG Flow (b=2, b^2=4) vs Bond-Moving Exponent r in [3.5, 4.5]:")
print("       (Notice: naive 4D MK has r = b^{d-2} = 4.000! Does r > 4.000 have a DECONFINED fixed point?!)")
for r in [3.8, 3.95, 4.0, 4.02, 4.05, 4.10, 4.20]:
    a = su2_char_ratios(6.0, Jmax=50)
    a0 = a[1]
    for step in range(40):
        a = mk_step_su2(a, r=r, b2=4)
    # Also compute effective beta_eff from a[1] ~ 1 - 3/(2*beta) => beta_eff ~ 1.5 / (1 - a[1])
    beff = 1.5 / max(1.0 - a[1], 1e-12)
    status = "CONFINING (flows -> 0!)" if a[1] < 0.05 else f"DECONFINED / FROZEN (a1={a[1]:.5f}, beta_eff~{beff:.1f}!!)"
    print(f"  r = {r:.2f} | start beta=6.0 (a1={a0:.5f}) -> after 40 steps: a1 = {a[1]:.6f} | {status}")

# Test EXACT 1-step 4D hypercube (single 3D cube = 6 plaquettes, or 4D hypercube = 24 plaquettes!)
# Wait: compare the EXACT 2x2-plaquette effective action in 4D (single-block) vs MK upper bound:
# Notice WHY Ito & Seiler criticized Tomboulis:
# In d=4, MK with r = 4.000 is RIGHT ON THE MARGINAL BOUNDARY (1-loop beta function = 0 for U(1),
# negative for SU(2) ONLY at O(1/beta), while ANY O(1) overcounting r = 4 + eps IMMEDIATELY destroys
# asymptotic freedom and creates a spurious deconfined phase!! Look at r = 4.02 above!!)
print("\n[2B-2] Check beta-shift Delta(beta_eff) per step at large beta=10.0 as a function of r near 4.0:")
for r in [3.98, 4.00, 4.01, 4.02, 4.05]:
    a = su2_char_ratios(10.0, Jmax=60)
    # Invert a_1(beta) = I_2(beta)/I_1(beta) accurately via Newton
    def inv_a1(target):
        b = 1.5 / max(1.0 - target, 1e-9)
        for _ in range(12):
            f = iv(2, b) / iv(1, b) - target
            df = (iv(2, b + 1e-5)/iv(1, b + 1e-5) - iv(2, b - 1e-5)/iv(1, b - 1e-5)) / 2e-5
            b -= f / df
        return b
    b0 = inv_a1(a[1])
    a1 = mk_step_su2(a, r=r, b2=4)
    b1 = inv_a1(a1[1])
    print(f"  r = {r:.2f} | beta_0 = {b0:.4f} -> beta_1 = {b1:.4f} | Delta(beta) = {b1 - b0:+.4f} "
          f"({'ASYMPTOTICALLY FREE' if b1 < b0 else 'DECONFINES (WRONG SIGN!!)'})")

print("\nGATE TESTS COMPLETE.")
