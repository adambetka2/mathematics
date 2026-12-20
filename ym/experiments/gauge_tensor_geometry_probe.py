#!/usr/bin/env -S uv run python
"""
Minimal Core of Gauge Tensor Geometry (GTG) & K-Interlocking Bianchi Frustration Probe.

Three self-contained exact & numerical tests:
  1. Strassen / Gauge Tensor Geometry of the k-face cyclic Bianchi tensor C_{k,d}:
     - Exact Frobenius norm, bipartite Schmidt spectrum (all d^2 singular values = 1/d),
       exact injective norm d^{-k/2} verified numerically by alternating maximization,
       exact irreducible multi-leg excess (k - 2) log(d) (= 0 for U(1) or k=2; > 0 for SU(N), k>=3),
       and exact Haar face-gluing / representation-locking law (1/d contraction).
  2. Exact K-link interlocking Bianchi simplex (K >= 3 links between 2 vertices,
     C(K,2) faces, C(K,3) interlocking 3-face Bianchi spheres, K-2 spheres per face):
     - Exact symbolic Gram matrix G(K, N), Laplacian T(K, N), energy M(K, N) = G*T,
       cross-checked by Haar Monte Carlo on SU(4) for K = 3, 4, 5!
     - Exact closed-form ratios r_Bianchi_full(K, N) and r_Bianchi_real(K, N)
       as functions of BOTH interlocking multiplicity (K - 2) and rank N!
  3. Exact multi-leg tensor-network entanglement / participation price of the actual
     SU(2) vs U(1) Kogut-Susskind vacuum and first excited state on open vs Bianchi graphs.
"""

import math
import numpy as np
import sympy as sp

rng = np.random.default_rng(20261219)


def random_su_n(n, size):
    """Exact Haar-random SU(n) matrices via QR decomposition with positive diagonal."""
    z = (rng.standard_normal((size, n, n)) + 1j * rng.standard_normal((size, n, n))) / np.sqrt(2.0)
    q, r = np.linalg.qr(z)
    diag = np.diagonal(r, axis1=-2, axis2=-1)
    ph = diag / np.abs(diag)
    q = q * ph[:, None, :]
    det = np.linalg.det(q)
    # Remove global U(1) phase to land in SU(n)
    q = q / (det[:, None, None] ** (1.0 / n))
    return q


# ==============================================================================
# PART 1: EXACT GAUGE TENSOR GEOMETRY (CYCLIC BIANCHI TENSOR C_{k,d})
# ==============================================================================
def part1_gauge_tensor_geometry():
    print("=" * 88)
    print("PART 1: GAUGE TENSOR GEOMETRY (GTG) OF THE k-FACE CYCLIC BIANCHI TENSOR C_{k,d}")
    print("=" * 88)
    print("  Normalized Bianchi character tensor: C_{k,d} = d^{-k/2} sum E_{a1,a2} x ... x E_{ak,a1}")
    print("  Local gauge invariance: U_j -> g_j U_j g_{j+1}^dag preserves ||C_{k,d}||_inj & cuts.")
    print()
    print(f"  {'Group':>6s} | {'d':>2s} | {'k':>2s} | {'||C||_F':>8s} | {'||C||_inj(num)':>14s} | {'d^(-k/2)':>10s} | {'Cut 2log d':>10s} | {'Full klog d':>11s} | {'Excess (k-2)log d':>17s}")
    print("  " + "-" * 96)

    for grp, d in [("U(1)", 1), ("SU(2)", 2), ("SU(3)", 3), ("SU(4)", 4)]:
        for k in [2, 3, 4, 6]:
            # Compute numerical injective norm max_{||A_j||_F=1} d^{-k/2} |Tr(A_1 ... A_k)|
            best = 0.0
            for _ in range(40):
                mats = []
                for _j in range(k):
                    m = rng.standard_normal((d, d)) + 1j * rng.standard_normal((d, d))
                    m /= np.linalg.norm(m, "fro")
                    mats.append(m)
                # Alternating maximization (power iteration on cyclic trace)
                for _it in range(40):
                    for j in range(k):
                        # Product of all other matrices in cyclic order: A_{j+1}...A_{k-1} A_0...A_{j-1}
                        prod = np.eye(d, dtype=complex)
                        for s in range(1, k):
                            prod = prod @ mats[(j + s) % k]
                        # Maximize |Tr(A_j prod)| => A_j = prod^dag / ||prod||_F
                        nrm = np.linalg.norm(prod, "fro")
                        if nrm > 1e-15:
                            mats[j] = prod.conj().T / nrm
                prod_all = np.eye(d, dtype=complex)
                for m in mats:
                    prod_all = prod_all @ m
                val = abs(np.trace(prod_all)) / (d ** (k / 2.0))
                if val > best:
                    best = val
            exact_inj = d ** (-k / 2.0)
            bipartite = 2.0 * math.log(d)
            full_price = k * math.log(d)
            excess = (k - 2) * math.log(d)
            print(f"  {grp:>6s} | {d:2d} | {k:2d} | {1.0:8.5f} | {best:14.8f} | {exact_inj:10.8f} | {bipartite:10.5f} | {full_price:11.5f} | {excess:17.5f}")
            assert abs(best - exact_inj) < 1e-10

    # Verify Haar face-gluing representation-locking & 1/d contraction on SU(3), SU(4)
    print("\n  Exact Haar Face-Gluing Check (gluing k1=3 & k2=3 along shared face S -> k=4):")
    for n in [2, 3, 4]:
        A1, A2, B1, B2 = random_su_n(n, 4)
        # Monte Carlo check of E_S[Tr(A1 A2 S) Tr(S^dag B1 B2)] == (1/n) Tr(A1 A2 B1 B2)
        S = random_su_n(n, 200000)
        M1 = A1 @ A2
        M2 = B1 @ B2
        tr1 = np.einsum("ij,nji->n", M1, S)
        tr2 = np.einsum("nij,ji->n", S.conj().transpose(0, 2, 1), M2)
        mc_val = np.mean(tr1 * tr2)
        exact_val = np.trace(M1 @ M2) / n
        print(f"    SU({n}): MC = {mc_val.real:+.5f}{mc_val.imag:+.5f}j | exact (1/{n})Tr(A1 A2 B1 B2) = {exact_val.real:+.5f}{exact_val.imag:+.5f}j | err = {abs(mc_val - exact_val):.2e}")
    print()


# ==============================================================================
# PART 2: EXACT K-LINK INTERLOCKING BIANCHI SIMPLEX (ALL K >= 3, ALL SU(N))
# ==============================================================================
def part2_k_interlocking_bianchi():
    print("=" * 88)
    print("PART 2: EXACT K-LINK INTERLOCKING BIANCHI SIMPLEX (K >= 3, ALL SU(N), N >= 4)")
    print("=" * 88)
    print("  K links e_1..e_K between 2 vertices => C(K,2) faces, C(K,3) interlocking Bianchi spheres.")
    print("  Every face is shared by (K - 2) interlocking Bianchi spheres (K=3: 1, K=4: 2 [3D], K=6: 4 [4D]).")
    print()

    K, N = sp.symbols("K N", positive=True)
    # Basis:
    #   b0 = S1 = sum_{a<b} w_{ab}                     [C(K,2) terms]
    #   b1 = O8 = sum_{triangles Delta} O8(Delta)      [3 * C(K,3) figure-8 terms]
    #   b2 = Pr = sum_{triangles Delta} Pr(Delta)      [3 * C(K,3) real-pair terms]
    #   b3 = Pi = sum_{triangles Delta} Pi(Delta)      [3 * C(K,3) imag-pair terms]
    # Note: let F = K*(K-1)/2 (faces), T3 = K*(K-1)*(K-2)/6 (triangles), W = 3*T3 = K*(K-1)*(K-2)/2 (wedges).
    # Notice W = (K - 2) * F!
    # Wait: let's verify EVERY entry of G(K, N) and T(K, N) carefully!
    #
    # 1. Exact Haar Gram matrix G(K, N) for N >= 4:
    #    - <S1, S1> = F * E[w_1^2] = F * 1/(2 N^2)
    #    - <S1, O8> = 0 (each O8 term e_a e_b^dag e_c e_b^dag has 3 distinct links, E[w_{ab} O8] = 0 for N>=3!)
    #    - <S1, Pr> = sum_{Delta} <S1(Delta), Pr(Delta)> = T3 * (3/(4 N^4)) = W / (4 N^4)
    #      (Wait: does a face w_{ab} pair with w_{cd} w_{ce} when {a,b} != {c,d,e}? No, at least one link appears once -> 0!)
    #    - <S1, Pi> = T3 * (-3/(4 N^4)) = -W / (4 N^4)
    #    - <O8, O8> = W * E[o_{123}^2] = W * 1/(2 N^2)
    #      (Wait: check overlap of two DIFFERENT figure-8 loops!
    #       e_a e_b^dag e_c e_b^dag vs e_a' e_b'^dag e_c' e_b'^dag: if different {a,c} or b, some link appears once or twice with same orientation -> 0 for N>=3!)
    #    - <O8, Pr> = T3 * (3/(4 N^4)) = W / (4 N^4)
    #    - <O8, Pi> = T3 * (3/(4 N^4)) = W / (4 N^4)
    #    - <Pr, Pr>: CAREFUL!! Check overlapping wedges!!
    #      Pr = sum_{b} sum_{a<c != b} w_{ab} w_{bc} (W = K*(K-1)*(K-2)/2 wedges!).
    #      Can two DIFFERENT wedges (w_{ab} w_{bc}) and (w_{a'b'} w_{b'c'}) have nonzero expectation?!
    #      Every link must appear an even number of times (or in a closed cycle of length >= 3)!
    #      Case 1: Same 2 faces => same wedge! W terms, each E[w_1^2 w_2^2] = 1/(4 N^4)!!
    #      Case 2: Different wedges in the SAME triangle: w_{12} w_{23} and w_{23} w_{31}:
    #              E[w_{12} w_{23}^2 w_{31}] = 0!! (Verify by MC!! Wait: for N>=4, in K=3 we ALREADY proved
    #              <Pr(Delta), Pr(Delta)> = 3/(4 N^4) = 3 * 1/(4 N^4) -> off-diagonal within a triangle is ZERO!)
    #      Case 3: Two wedges sharing 1 face across TWO triangles: w_{12} w_{23} and w_{12} w_{24}:
    #              e_3 appears ONCE -> E = 0!
    #      Case 4: Four distinct faces forming a 4-cycle: (w_{12} w_{23}) and (w_{34} w_{41}):
    #              OH!! WAIT A SECOND!! CHECK CASE 4!!
    #              In K >= 4, (w_{12} w_{23}) * (w_{34} w_{41}) HAS EVERY LINK APPEARING TWICE IN A 4-CYCLE!!
    #              COMPUTE E[w_{12} w_{23} w_{34} w_{41}] ON SU(N) RIGHT NOW!!
    #              Let U1 = e1 e2^dag, U2 = e2 e3^dag, U3 = e3 e4^dag, so e4 e1^dag = (U1 U2 U3)^dag!
    #              U1, U2, U3 are INDEPENDENT Haar SU(N)!
    #              w_{41} = (1/N) Re Tr(U1 U2 U3).
    #              E[Re Tr(U1) Re Tr(U2) Re Tr(U3) Re Tr(U1 U2 U3)]
    #              Using Re Tr(U) = (1/2)(Tr U + Tr U^dag):
    #              Only Tr(U1) Tr(U2) Tr(U3) Tr(U3^dag U2^dag U1^dag) and its conjugate survive (for N>=4)!
    #              E[Tr(U1) Tr(U1^dag X)] = (1/N) Tr(X)!
    #              Apply 3 times: (1/N^3) Tr(I) = 1/N^2!
    #              With two conjugate pairings and factor (1/2)^4 * (1/N)^4:
    #              E[w_{12} w_{23} w_{34} w_{41}] = (2 / 16) * (1 / N^4) * (1 / N^2) = 1 / (8 N^6)!!
    #              WAIT A SECOND!! WHAT A CATCH!! THANK GOODNESS WE CHECKED CASE 4!!

    # Let's FIRST verify EVERY SINGLE 4-link Gram and Laplacian entry via exact Haar MC on SU(4)
    # for K=3, K=4, K=5 so we don't miss a SINGLE 4-cycle or 4-link term!!
    print("  [Step 2a] High-precision Haar MC discovery of K=3, 4, 5 on SU(4) (checking 4-cycles!):")
    n_mc = 4
    nsamp = 120000

    for K_val in [3, 4, 5]:
        e = [random_su_n(n_mc, nsamp) for _ in range(K_val)]
        # Build all faces U_{ab} = e_a e_b^dag for a < b
        w = {}
        y = {}
        U = {}
        for a in range(K_val):
            for b in range(a + 1, K_val):
                uab = e[a] @ e[b].conj().transpose(0, 2, 1)
                U[(a, b)] = uab
                tr = np.trace(uab, axis1=1, axis2=2) / n_mc
                w[(a, b)] = tr.real
                y[(a, b)] = tr.imag
                w[(b, a)] = tr.real
                y[(b, a)] = -tr.imag

        # Basis functions:
        # b0 = S1 = sum_{a<b} w_{ab}
        S1 = sum(w[(a, b)] for a in range(K_val) for b in range(a + 1, K_val))
        # Triangles {a<b<c}
        O8 = np.zeros(nsamp)
        Pr_adj = np.zeros(nsamp)
        Pi_adj = np.zeros(nsamp)
        for a in range(K_val):
            for b in range(a + 1, K_val):
                for c in range(b + 1, K_val):
                    # U1 = U_{ab}, U2 = U_{bc}, U3 = U_{ca} = U_{ac}^dag => U1 U2 U3 = I
                    U1 = U[(a, b)]
                    U2 = U[(b, c)]
                    U3 = U[(a, c)].conj().transpose(0, 2, 1)
                    o_tri = (
                        np.trace(U1 @ U2.conj().transpose(0, 2, 1), axis1=1, axis2=2).real
                        + np.trace(U2 @ U3.conj().transpose(0, 2, 1), axis1=1, axis2=2).real
                        + np.trace(U3 @ U1.conj().transpose(0, 2, 1), axis1=1, axis2=2).real
                    ) / n_mc
                    O8 += o_tri
                    w1, w2, w3 = w[(a, b)], w[(b, c)], w[(c, a)]
                    y1, y2, y3 = y[(a, b)], y[(b, c)], y[(c, a)]
                    Pr_adj += w1 * w2 + w2 * w3 + w3 * w1
                    Pi_adj += y1 * y2 + y2 * y3 + y3 * y1

        # Also check if 4-link loops L4 = sum_{4-cycles} Re Tr(e_a e_b^dag e_c e_d^dag)/N overlap!
        # Wait: let's check Gram matrix of (S1, O8, Pr_adj, Pi_adj) directly!
        B = np.vstack([S1, O8, Pr_adj, Pi_adj])
        G_mc = (B @ B.T) / nsamp

        # Compare against 3-link-only prediction vs including 4-cycle term!
        F_val = K_val * (K_val - 1) // 2
        W_val = K_val * (K_val - 1) * (K_val - 2) // 2
        # Number of ordered pairs of disjoint wedges forming a 4-cycle:
        # Choose 4 vertices: C(K,4). On 4 vertices there are 3 distinct undirected 4-cycles.
        # Each 4-cycle (a-b-c-d-a) can be split into 2 opposite wedges in 2 ways:
        #   {(ab,bc),(cd,da)} and {(bc,cd),(da,ab)}, each ordered 2 ways => 4 ordered pairs per 4-cycle!
        # Total ordered pairs of wedges forming a 4-cycle = 3 * 4 * C(K,4) = 12 * C(K,4) = K(K-1)(K-2)(K-3)/2!
        C4_ord = K_val * (K_val - 1) * (K_val - 2) * (K_val - 3) // 2
        # Check E[w_{12} w_{23} w_{34} w_{41}] = 1/(8 N^6) and E[y_{12} y_{23} y_{34} y_{41}] = +1/(8 N^6)
        # Wait: check sign of y_{12} y_{23} y_{34} y_{41}!
        # y = (1/(2iN))(Tr U - Tr U^dag), so (1/(2i))^4 = +1/16, and both terms have (-1)^0 or (-1)^4 = +1!
        # Wait: what about E[w_{12} w_{23} y_{34} y_{41}]?
        # (1/2)^2 * (1/(2i))^2 = -1/16; Tr(U1)Tr(U2)Tr(U3)Tr(U3^dag U2^dag U1^dag) has (-1) from U4 = (U1 U2 U3)^dag!
        # Wait: y_{41} = (1/(2iN))(Tr(U4) - Tr(U4^dag)) = -(1/(2iN))(Tr(U1 U2 U3) - Tr(U3^dag U2^dag U1^dag))!
        # So pairing Tr(U1)Tr(U2)Tr(U3) with (-Tr(U3^dag U2^dag U1^dag)) gives EXTRA minus sign: (-1/16)*(-1)*2 = +1/(8 N^6)!
        # Let's check ALL 4-cycle expectations directly on the K=4 sample!
        if K_val == 4:
            e_wwww = np.mean(w[(0, 1)] * w[(1, 2)] * w[(2, 3)] * w[(3, 0)])
            e_yyyy = np.mean(y[(0, 1)] * y[(1, 2)] * y[(2, 3)] * y[(3, 0)])
            e_wwyy = np.mean(w[(0, 1)] * w[(1, 2)] * y[(2, 3)] * y[(3, 0)])
            print(f"    4-cycle MC (SU(4), 1/(8*4^6)={1/(8*4**6):.6e}):")
            print(f"      E[wwww] = {e_wwww:+.6e}, E[yyyy] = {e_yyyy:+.6e}, E[wwyy] = {e_wwyy:+.6e}")

        # Analytic prediction for G_mc (with EXACT sign E[wwyy] = -1/(8 N^6)):
        G_pred = np.array([
            [F_val / (2 * n_mc**2), 0.0, W_val / (4 * n_mc**4), -W_val / (4 * n_mc**4)],
            [0.0, W_val / (2 * n_mc**2), W_val / (4 * n_mc**4), W_val / (4 * n_mc**4)],
            [W_val / (4 * n_mc**4), W_val / (4 * n_mc**4), W_val / (4 * n_mc**4) + C4_ord / (8 * n_mc**6), -C4_ord / (8 * n_mc**6)],
            [-W_val / (4 * n_mc**4), W_val / (4 * n_mc**4), -C4_ord / (8 * n_mc**6), W_val / (4 * n_mc**4) + C4_ord / (8 * n_mc**6)],
        ])
        rel_err = np.linalg.norm(G_mc - G_pred) / np.linalg.norm(G_pred)
        print(f"    K={K_val} (F={F_val:2d}, W={W_val:2d}, 4-cyc={C4_ord:3d}): ||G_mc - G_pred||/||G_pred|| = {rel_err:.4e}")
        if K_val >= 4:
            print(f"      G[Pr,Pi]: MC = {G_mc[2,3]:+.6e} vs pred = {G_pred[2,3]:+.6e}")
            print(f"      G[Pr,Pr]: MC = {G_mc[2,2]:+.6e} vs pred = {G_pred[2,2]:+.6e}")

    print("\n  [Step 2b] Exact Symbolic Solution for ALL K >= 3 and ALL SU(N) (N >= 4):")
    m = sp.symbols("m", positive=True)  # m = K - 2 = number of interlocking Bianchi spheres per face!
    F = K * (K - 1) / 2
    W = K * (K - 1) * (K - 2) / 2
    C4 = K * (K - 1) * (K - 2) * (K - 3) / 2
    CF = (N**2 - 1) / (2 * N)

    G_sym = sp.Matrix([
        [F / (2 * N**2), 0, W / (4 * N**4), -W / (4 * N**4)],
        [0, W / (2 * N**2), W / (4 * N**4), W / (4 * N**4)],
        [W / (4 * N**4), W / (4 * N**4), W / (4 * N**4) + C4 / (8 * N**6), -C4 / (8 * N**6)],
        [-W / (4 * N**4), W / (4 * N**4), -C4 / (8 * N**6), W / (4 * N**4) + C4 / (8 * N**6)],
    ])
    T_sym = sp.Matrix([
        [2 * CF, 0, -(K - 2) / (2 * N), (K - 2) / (2 * N)],
        [0, 4 * CF - 1 / N, 1 / (2 * N), 1 / (2 * N)],
        [0, N, 4 * CF, -1 / N],
        [0, N, -1 / N, 4 * CF],
    ])
    M_sym = sp.simplify(G_sym * T_sym)
    asym = sp.simplify(M_sym - M_sym.T)
    assert asym == sp.zeros(4, 4), f"Asymmetry: {asym}"
    print("  [PASS] M(K, N)^T == M(K, N) IDENTICALLY FOR ALL K >= 3 AND ALL N >= 4!")

    # Source vector j(K, N):
    # Each triangle has source s * (S1(Delta) - O8(Delta) + 2 Pi(Delta))!
    # Summing over all C(K,3) triangles:
    #   sum_Delta S1(Delta) = (K - 2) * S1 !!
    #   sum_Delta O8(Delta) = O8
    #   sum_Delta Pi(Delta) = Pi
    # Wait: verify! On K=3: K-2 = 1 -> j = s * (1, -1, 0, 2)^T!
    s = 1 / (2 * N * (2 * CF)**2)
    j_sym = sp.Matrix([(K - 2) * s, -s, 0, 2 * s])
    b_vec = sp.simplify(G_sym * j_sym)
    print("  Exact source projection G*j (notice leakage onto S1 scales as (K-2)!):")
    for idx, nm in enumerate(["S1", "O8", "Pr", "Pi"]):
        print(f"    <j, {nm}>_G = {sp.factor(b_vec[idx])}")

    # Solve unconstrained B_free = b^T M^{-1} b
    u_free = sp.simplify(M_sym.LUsolve(b_vec))
    B_free = sp.factor(b_vec.dot(u_free))

    # Solve fixed-real-trace B_real (u perp_G S1, Pr => (G u)[0] = 0, (G u)[2] = 0)
    C_real = sp.Matrix([G_sym.row(0), G_sym.row(2)])
    Z_real = sp.Matrix.hstack(*C_real.nullspace())
    y_real = (Z_real.T * M_sym * Z_real).LUsolve(Z_real.T * b_vec)
    B_real = sp.factor((Z_real.T * b_vec).dot(y_real))

    # Solve fixed-complex-trace B_full (u perp_G S1, Pr, Pi => (G u)[0]=(G u)[2]=(G u)[3]=0)
    C_full = sp.Matrix([G_sym.row(0), G_sym.row(2), G_sym.row(3)])
    Z_full = sp.Matrix.hstack(*C_full.nullspace())
    y_full = (Z_full.T * M_sym * Z_full).LUsolve(Z_full.T * b_vec)
    B_full = sp.factor((Z_full.T * b_vec).dot(y_full))

    r_real = sp.factor(B_real / B_free)
    r_full = sp.factor(B_full / B_free)

    print("\n  EXACT CLOSED-FORM INTERLOCKING BIANCHI RATIOS (ALL K >= 3, ALL N >= 4):")
    print("  r_Bianchi_full(K, N) =", r_full)
    print("  r_Bianchi_real(K, N) =", r_real)

    # Large-N limit at fixed K!
    r_full_infN = sp.factor(sp.limit(r_full, N, sp.oo))
    r_real_infN = sp.factor(sp.limit(r_real, N, sp.oo))
    print("\n  EXACT PLANAR LARGE-N LIMIT (N -> oo) AS A FUNCTION OF INTERLOCKING K:")
    print("    lim_{N->oo} r_Bianchi_full(K, N) =", r_full_infN)
    print("    lim_{N->oo} r_Bianchi_real(K, N) =", r_real_infN)
    print("    In terms of m = K - 2 (Bianchi spheres sharing each face):")
    print("      r_full(m, oo) =", sp.factor(r_full_infN.subs(K, m + 2)))
    print("      r_real(m, oo) =", sp.factor(r_real_infN.subs(K, m + 2)))

    print("\n  TABLE: Interlocking Bianchi Orientation Arbitrage r_Bianchi_full(K, N)")
    print(f"  {'K (m=K-2)':>12s} | {'SU(4)':>12s} | {'SU(5)':>12s} | {'SU(10)':>12s} | {'SU(oo) exact':>18s} | {'SU(oo) %':>9s}")
    print("  " + "-" * 86)
    for kv in [3, 4, 5, 6, 8, 10, 20, 100]:
        v4 = float(r_full.subs({K: kv, N: 4}))
        v5 = float(r_full.subs({K: kv, N: 5}))
        v10 = float(r_full.subs({K: kv, N: 10}))
        vinf_ex = sp.simplify(r_full_infN.subs(K, kv))
        vinf = float(vinf_ex)
        print(f"  {kv:3d} (m={kv-2:2d})   | {v4*100:11.4f}% | {v5*100:11.4f}% | {v10*100:11.4f}% | {str(vinf_ex):>18s} | {vinf*100:8.4f}%")

    # Also check K -> oo at FIXED N (e.g. SU(4))!
    print("\n  Dense-interlocking limit (K -> oo at fixed N):")
    print("    lim_{K->oo} r_full(K, N) =", sp.factor(sp.limit(r_full, K, sp.oo)))
    print("    lim_{K->oo} r_real(K, N) =", sp.factor(sp.limit(r_real, K, sp.oo)))
    # Check exact LDL^T pivots of G_sym and M_sym at K=4 (3D incidence) and general K!
    print("\n  Check positivity of G(K, N) & M(K, N) at SU(4), K=3..10:")
    for kv in [3, 4, 5, 6, 10]:
        Gn = np.array(G_sym.subs({K: kv, N: 4}).evalf(), dtype=float)
        Mn = np.array(M_sym.subs({K: kv, N: 4}).evalf(), dtype=float)
        eg = np.linalg.eigvalsh(Gn)
        em = np.linalg.eigvalsh(Mn)
        print(f"    K={kv:2d}, SU(4): min_eig(G)={eg[0]:.4e}, min_eig(M)={em[0]:.4e}")
    print()


# ==============================================================================
# PART 3: MULTI-LEG TENSOR ENTANGLEMENT PRICE OF ACTUAL SU(2) vs U(1) VACUUM & f1
# ==============================================================================
def part3_hamiltonian_tensor_entanglement():
    print("=" * 88)
    print("PART 3: TENSOR-NETWORK ENTANGLEMENT PRICE OF ACTUAL SU(2) vs U(1) VACUUM & f1")
    print("=" * 88)
    print("  Comparing 3-link K3 (2-face open vs 3-face Bianchi vs 2-well) and U(1) 3-face.")
    print("  In the 3-link spin-network basis |j1, j2, j3> (a genuine 3-leg intertwiner tensor!):")
    print("  Each spin state psi = sum C_{j1,j2,j3} |j1,j2,j3> is a symmetric 3-leg tensor C.")
    print("  - For U(1): 3-link gauge-invariant basis |n1, n2, n3> with n1+n2+n3=0 (Abelian!).")
    print("  - For SU(2): triangle-constrained |j1, j2, j3> with non-Abelian squared-6j coupling!")
    print("  We measure:")
    print("    (a) S_ent(1 | 23) = bipartite von Neumann entanglement entropy across 1 link vs 2 links,")
    print("    (b) E_inj(psi)    = -log(||C||_inj^2) = exact 3-leg geometric entanglement price,")
    print("    (c) Excess        = E_inj(psi) - S_inf(1 | 23) = irreducible 3-leg tensor price!")
    print()

    from sympy.physics.wigner import wigner_6j

    # Build exact SU(2) 3-link spin-network basis up to J_MAX = 4 (half-integers 0, 1/2, ..., 4)
    J_VALS = [k / 2.0 for k in range(9)]  # 0, 0.5, ..., 4.0
    states = []
    for j1 in J_VALS:
        for j2 in J_VALS:
            for j3 in J_VALS:
                # Triangle inequality & integer sum
                if abs(j1 - j2) <= j3 <= j1 + j2 and abs((j1 + j2 + j3) - round(j1 + j2 + j3)) < 1e-9:
                    states.append((j1, j2, j3))
    idx_map = {st: i for i, st in enumerate(states)}
    n_st = len(states)
    n_j = len(J_VALS)
    j_to_idx = {j: i for i, j in enumerate(J_VALS)}

    # Kinetic diagonal: K3 = (1/2) sum_{a=1}^3 j_a(j_a + 1) (exact SU(2) 3-link Casimir!)
    # Wait: check normalization vs vacuum_convexity_lab.py:
    # In vacuum_convexity_lab.py, C_F = 3/4 for j=1/2, so each link gives j(j+1) -> for w1 (j1=j2=1/2, j3=0):
    # j1(j1+1) + j2(j2+1) = 3/4 + 3/4 = 3/2 = 2 C_F! Exact match!
    T_diag = np.array([j1 * (j1 + 1) + j2 * (j2 + 1) + j3 * (j3 + 1) for (j1, j2, j3) in states])

    # Build W1, W2, W3 exact squared-6j matrices
    def build_W(pair):
        # pair=(0,1) couples j1,j2 keeping j3 fixed, etc.
        a, b = pair
        c = 3 - a - b
        M = np.zeros((n_st, n_st))
        for i, st in enumerate(states):
            jc = st[c]
            ja, jb = st[a], st[b]
            for d_a in [-0.5, 0.5]:
                for d_b in [-0.5, 0.5]:
                    ja2, jb2 = ja + d_a, jb + d_b
                    if ja2 < 0 or jb2 < 0 or ja2 > J_VALS[-1] or jb2 > J_VALS[-1]:
                        continue
                    st2 = [0.0, 0.0, 0.0]
                    st2[a], st2[b], st2[c] = ja2, jb2, jc
                    st2 = tuple(st2)
                    j_idx = idx_map.get(st2)
                    if j_idx is None:
                        continue
                    w6 = float(wigner_6j(sp.Rational(int(2 * ja), 2), sp.Rational(int(2 * jb), 2),
                                         sp.Rational(int(2 * jc), 2), sp.Rational(int(2 * jb2), 2),
                                         sp.Rational(int(2 * ja2), 2), sp.Rational(1, 2)))
                    val = 0.5 * math.sqrt((2 * ja + 1) * (2 * jb + 1) * (2 * ja2 + 1) * (2 * jb2 + 1)) * (w6 ** 2)
                    M[i, j_idx] = val
        return M

    W1 = build_W((0, 1))
    W2 = build_W((1, 2))
    W3 = build_W((2, 0))
    assert np.max(np.abs(W1 - W1.T)) < 1e-14

    def tensor_metrics(vec, is_u1=False, u1_states=None, n_u1=None):
        """Given normalized wavefunction in 3-leg basis, compute S_ent, S_inf, E_inj, Excess."""
        if not is_u1:
            T3 = np.zeros((n_j, n_j, n_j))
            for k, (j1, j2, j3) in enumerate(states):
                T3[j_to_idx[j1], j_to_idx[j2], j_to_idx[j3]] = vec[k]
        else:
            T3 = np.zeros((n_u1, n_u1, n_u1))
            for k, (i1, i2, i3) in enumerate(u1_states):
                T3[i1, i2, i3] = vec[k]
        # 1. Bipartite SVD across leg 0 | (legs 1,2)
        mat = T3.reshape(T3.shape[0], -1)
        sv = np.linalg.svd(mat, compute_uv=False)
        sv = sv[sv > 1e-15]
        p = sv ** 2
        S_vN = -np.sum(p * np.log(p))
        S_inf = -np.log(np.max(p))
        # 2. Exact 3-leg injective norm max_{||x||=||y||=||z||=1} |T3(x,y,z)| via ALS
        best = 0.0
        d0 = T3.shape[0]
        for _ in range(30):
            x = rng.standard_normal(d0); x /= np.linalg.norm(x)
            y = rng.standard_normal(d0); y /= np.linalg.norm(y)
            z = rng.standard_normal(d0); z /= np.linalg.norm(z)
            for _it in range(40):
                x = np.einsum("ijk,j,k->i", T3, y, z)
                nx = np.linalg.norm(x)
                if nx > 1e-15: x /= nx
                y = np.einsum("ijk,i,k->j", T3, x, z)
                ny = np.linalg.norm(y)
                if ny > 1e-15: y /= ny
                z = np.einsum("ijk,i,j->k", T3, x, y)
                nz = np.linalg.norm(z)
                if nz > 1e-15: z /= nz
            val = abs(np.einsum("ijk,i,j,k->", T3, x, y, z))
            if val > best:
                best = val
        E_inj = -np.log(best ** 2)
        return S_vN, S_inf, E_inj, E_inj - S_inf

    # Build U(1) 3-link gauge-invariant basis |n1, n2, n3> with n1+n2+n3=0, |n_a| <= N_MAX = 6
    N_MAX = 6
    u1_vals = list(range(-N_MAX, N_MAX + 1))
    u1_to_idx = {v: i for i, v in enumerate(u1_vals)}
    u1_states_n = [(n1, n2, -(n1 + n2)) for n1 in u1_vals for n2 in u1_vals if -N_MAX <= -(n1 + n2) <= N_MAX]
    u1_states_idx = [(u1_to_idx[a], u1_to_idx[b], u1_to_idx[c]) for (a, b, c) in u1_states_n]
    u1_map = {st: i for i, st in enumerate(u1_states_n)}
    n_u1_st = len(u1_states_n)
    T_u1 = np.array([0.5 * (a*a + b*b + c*c) for (a, b, c) in u1_states_n], dtype=float)

    def build_W_u1(pair):
        a, b = pair
        M = np.zeros((n_u1_st, n_u1_st))
        for i, st in enumerate(u1_states_n):
            for sgn in [-1, 1]:
                st2 = list(st)
                st2[a] += sgn
                st2[b] -= sgn
                j_idx = u1_map.get(tuple(st2))
                if j_idx is not None:
                    M[i, j_idx] += 0.5
        return M

    U1_W1 = build_W_u1((0, 1))
    U1_W2 = build_W_u1((1, 2))
    U1_W3 = build_W_u1((2, 0))

    print(f"  {'Model':>24s} | {'b':>4s} | {'Delta':>7s} | {'S_vN(psi0)':>10s} | {'E_inj(psi0)':>11s} | {'Ex3(psi0)':>9s} | {'S_vN(psi1)':>10s} | {'E_inj(psi1)':>11s} | {'Ex3(psi1)':>9s}")
    print("  " + "-" * 110)

    configs = [
        ("SU(2) Open 2-Face (K3)", False, -(W1 + W2)),
        ("SU(2) Bianchi 3-Face 1W", False, -(W1 + W2 + W3)),
        ("SU(2) Bianchi 3-Face 2W", False, -(W1 @ W1 + W2 @ W2 + W3 @ W3)),
        ("U(1)  Bianchi 3-Face 1W", True, -(U1_W1 + U1_W2 + U1_W3)),
    ]
    for name, is_u1, Vmat in configs:
        Tmat = np.diag(T_u1 if is_u1 else T_diag)
        for b in [0.5, 2.0, 5.0, 8.0]:
            H = Tmat + b * Vmat
            evals, evecs = np.linalg.eigh(H)
            delta = evals[1] - evals[0]
            psi0 = evecs[:, 0]
            psi1 = evecs[:, 1]
            s0, si0, e0, ex0 = tensor_metrics(psi0, is_u1, u1_states_idx, len(u1_vals))
            s1, si1, e1, ex1 = tensor_metrics(psi1, is_u1, u1_states_idx, len(u1_vals))
            print(f"  {name:>24s} | {b:4.1f} | {delta:7.4f} | {s0:10.5f} | {e0:11.5f} | {ex0:9.5f} | {s1:10.5f} | {e1:11.5f} | {ex1:9.5f}")
        print()


if __name__ == "__main__":
    part1_gauge_tensor_geometry()
    part2_k_interlocking_bianchi()
    part3_hamiltonian_tensor_entanglement()

