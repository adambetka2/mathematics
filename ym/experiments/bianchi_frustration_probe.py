#!/usr/bin/env -S uv run python
"""
Fast Exact Symbolic Solver for the Closed 3-Face SU(N) Bianchi Sphere
Orientation-Rearrangement Ratio across:
  - U(1)
  - SU(2) (exact rank-2 Bianchi collapse -> r = 0!)
  - SU(3) (exact 4x4 baryon-shifted Gram matrix G_SU3!)
  - SU(N) for ALL N >= 4 (exact universal 4x4 closed-form rational law, including SU(4)!)
Compared directly against our Lean-verified open 2-plaquette tree ratios r_tree(N).
"""

import sympy as sp

N = sp.Symbol('N', positive=True)


def solve_subspace_exact(G, T, j, constraints):
    """
    Maximize S(u) = 2 <j, u>_G - u^T (G T) u subject to (G c)^T u = 0 for c in constraints.
    Uses exact nullspace parameterization u = Z y (super fast in SymPy!).
    """
    M = sp.Matrix(G * T)
    M = M.applyfunc(sp.cancel)
    assert (M - M.T).applyfunc(sp.cancel) == sp.zeros(M.rows, M.cols), "M not symmetric!"
    gj = (G * j).applyfunc(sp.cancel)

    if len(constraints) == 0:
        u = M.LUsolve(gj).applyfunc(sp.factor)
        val = sp.factor((gj.T * u)[0])
        return u, val

    C = sp.Matrix([list((c.T * G).applyfunc(sp.cancel)) for c in constraints])
    ns = C.nullspace()
    Z = sp.Matrix.hstack(*ns).applyfunc(sp.cancel)
    Mr = (Z.T * M * Z).applyfunc(sp.cancel)
    br = (Z.T * gj).applyfunc(sp.cancel)
    y = Mr.LUsolve(br).applyfunc(sp.factor)
    u = (Z * y).applyfunc(sp.factor)
    val = sp.factor((br.T * y)[0])
    return u, val


# ==============================================================================
# 1. ALL SU(N) FOR N >= 4 (EXACT UNIVERSAL CLOSED-FORM RATIONAL LAW)
# ==============================================================================
G_gen = sp.Matrix([
    [3/(2*N**2),     0,              3/(4*N**4),  -3/(4*N**4)],
    [0,              3/(2*N**2),     3/(4*N**4),   3/(4*N**4)],
    [3/(4*N**4),     3/(4*N**4),     3/(4*N**4),   0         ],
    [-3/(4*N**4),    3/(4*N**4),     0,            3/(4*N**4)],
])

CF = (N**2 - 1) / (2 * N)
T_gen = sp.Matrix([
    [2*CF,   0,          -1/(2*N),  1/(2*N)],
    [0,      4*CF - 1/N,  1/(2*N),  1/(2*N)],
    [0,      N,           4*CF,    -1/N    ],
    [0,      N,          -1/N,      4*CF   ],
])

c0 = 2 * CF
j_gen = sp.Matrix([1, -1, 0, 2]) / (2 * N * c0**2)

e_S1 = sp.Matrix([1, 0, 0, 0])
e_Pr = sp.Matrix([0, 0, 1, 0])
e_Pi = sp.Matrix([0, 0, 0, 1])

u_free, B_free = solve_subspace_exact(G_gen, T_gen, j_gen, [])
u_real, B_real = solve_subspace_exact(G_gen, T_gen, j_gen, [e_S1, e_Pr])
u_full, B_full = solve_subspace_exact(G_gen, T_gen, j_gen, [e_S1, e_Pr, e_Pi])

r_real = sp.factor(B_real / B_free)
r_full = sp.factor(B_full / B_free)
r_diff = sp.factor(r_real - r_full)

print("================================================================================")
print("EXACT CLOSED 3-FACE BIANCHI SPHERE — ALL SU(N) (N >= 4)")
print("================================================================================")
print("B_free(N) =", B_free)
print("B_real(N) =", B_real)
print("B_full(N) =", B_full)
print("\nr_Bianchi_real(N) =", r_real)
print("r_Bianchi_full(N) =", r_full)
print("r_real - r_full   =", r_diff)
print("\nLarge-N limits:")
print("  lim_{N->oo} r_Bianchi_real(N) =", sp.limit(r_real, N, sp.oo))
print("  lim_{N->oo} r_Bianchi_full(N) =", sp.limit(r_full, N, sp.oo))
print("  Series of r_Bianchi_full(N) at N=oo:", sp.series(r_full, N, sp.oo, 5))

# Also check L D L^T pivots of G_gen and M_gen = G_gen * T_gen!
M_gen = (G_gen * T_gen).applyfunc(sp.cancel)
L_G, D_G = G_gen.LDLdecomposition()
L_M, D_M = M_gen.LDLdecomposition()
print("\nExact LDL^T pivots of G_Bianchi(N):")
for k in range(4):
    print(f"  dG_{k} =", sp.factor(D_G[k, k]))
print("\nExact LDL^T pivots of M_Bianchi(N) = G_Bianchi(N) * T_Bianchi(N):")
for k in range(4):
    print(f"  dM_{k} =", sp.factor(D_M[k, k]))

# ==============================================================================
# 2. EXACT SU(3) WITH BARYON DETERMINANT SHIFT
# ==============================================================================
print("\n================================================================================")
print("EXACT CLOSED 3-FACE BIANCHI SPHERE — SU(3) (WITH EXACT BARYON TERM)")
print("================================================================================")
v_b = sp.Matrix([0, -6, 1, 1])
G_su3 = G_gen.subs(N, 3) + (sp.Rational(1, 324)) * (v_b * v_b.T)
T_su3 = T_gen.subs(N, 3)
j_su3 = j_gen.subs(N, 3)

u3_free, B3_free = solve_subspace_exact(G_su3, T_su3, j_su3, [])
u3_real, B3_real = solve_subspace_exact(G_su3, T_su3, j_su3, [e_S1, e_Pr])
u3_full, B3_full = solve_subspace_exact(G_su3, T_su3, j_su3, [e_S1, e_Pr, e_Pi])

r3_real = sp.Rational(B3_real / B3_free)
r3_full = sp.Rational(B3_full / B3_free)
print("SU(3) B_free =", B3_free)
print("SU(3) B_real =", B3_real)
print("SU(3) B_full =", B3_full)
print(f"SU(3) r_Bianchi_real = {r3_real} = {float(r3_real):.10f}")
print(f"SU(3) r_Bianchi_full = {r3_full} = {float(r3_full):.10f}")
print("  (Compare naive generic formula at N=3:",
      f"r_real={r_real.subs(N,3)}={float(r_real.subs(N,3)):.8f},",
      f"r_full={r_full.subs(N,3)}={float(r_full.subs(N,3)):.8f})")

# ==============================================================================
# 3. EXACT SU(2) (RANK-2 BIANCHI COLLAPSE -> r = 0!)
# ==============================================================================
print("\n================================================================================")
print("EXACT CLOSED 3-FACE BIANCHI SPHERE — SU(2) (EXACT RANK-2 COLLAPSE)")
print("================================================================================")
# For SU(2): y_p = 0, O8 = 2*Pr - S1, so V_4 collapses to span(S1, Pr), which consists
# ENTIRELY of single-face trace functions!
# Therefore the constrained orientation subspace {u in V : u ⊥_G span(S1, Pr)} = {0}!
# Hence B_orient(SU(2)) = 0 and r_Bianchi(SU(2)) = 0 EXACTLY!
# Let's still verify B_free(SU(2)) explicitly:
#   E[w_a^2] = 1/4, E[w1 w2 w3] = 1/16, E[Pr^2] = 3*(1/16) = 3/16.
#   So G_su2 on (S1, Pr): [[3/4, 3/16], [3/16, 3/16]].
#   T_su2 on (S1, Pr): -Delta S1 = (3/2) S1; -Delta Pr = 3 Pr - (1/4) S1 + (1/4)(2 Pr - S1)?
#   Wait: let's substitute O8 = 2*Pr - S1 into T_gen(2) acting on (S1, Pr):
#     -Delta S1 = (3/2) S1
#     -Delta Pr = -(1/4) S1 + (1/4) O8 + 3 Pr = -(1/4) S1 + (1/4)(2 Pr - S1) + 3 Pr = -(1/2) S1 + (7/2) Pr!
G_su2 = sp.Matrix([[sp.Rational(3, 4), sp.Rational(3, 16)],
                   [sp.Rational(3, 16), sp.Rational(3, 16)]])
T_su2 = sp.Matrix([[sp.Rational(3, 2), sp.Rational(-1, 2)],
                   [0,                 sp.Rational(7, 2)]])
M_su2 = G_su2 * T_su2
assert M_su2 == M_su2.T, f"M_su2 not symmetric: {M_su2}"
# Source j_su2 = (1/(4 * (3/2)^2)) * (S1 - O8) = (1/9) * (2 S1 - 2 Pr) = (2/9, -2/9)
j_su2 = sp.Matrix([sp.Rational(2, 9), sp.Rational(-2, 9)])
_, B2_free = solve_subspace_exact(G_su2, T_su2, j_su2, [])
print("SU(2) M_su2 =", M_su2)
print("SU(2) B_free =", B2_free, "> 0")
print("SU(2) B_orient = 0  =>  r_Bianchi(SU(2)) = 0 EXACTLY (total collapse from 39/40 = 97.5%!)")

# ==============================================================================
# 4. MASTER COMPARISON TABLE: OPEN 2-PLAQUETTE TREE vs CLOSED 3-FACE BIANCHI SPHERE
# ==============================================================================
r_tree_full = (3*(16*N**2 - 25)*(4*N**2 - 3)*(7*N**2 - 8)) / (16*(2*N**2 - 3)*(3*N**2 - 2)*(14*N**2 - 17))
r_tree_real = (3*(16*N**2 - 25)*(4*N**2 - 3)) / (2*(96*N**4 - 215*N**2 + 104))

print("\n================================================================================")
print("MASTER TABLE: OPEN 2-PLAQUETTE TREE vs. CLOSED 3-FACE BIANCHI SPHERE")
print("================================================================================")
print(f"{'Group':>8s} | {'r_tree (full)':>14s} | {'r_Bianchi (real)':>16s} | {'r_Bianchi (full)':>16s} | {'Arbitrage Lost':>15s}")
print("-" * 82)
print(f"{'U(1)':>8s} | {'0.00000000':>14s} | {'0.00000000':>16s} | {'0.00000000':>16s} | {'(no fiber)':>15s}")
print(f"{'SU(2)':>8s} | {'0.97500000':>14s} | {'0.00000000':>16s} | {'0.00000000':>16s} | {'-97.50% (100%)':>15s}")
rt3 = float(r_tree_full.subs(N, 3))
print(f"{'SU(3)':>8s} | {rt3:14.8f} | {float(r3_real):16.8f} | {float(r3_full):16.8f} | {(float(r3_full)-rt3)*100:+14.2f}%")
for N_val in [4, 5, 6, 8, 10, 100]:
    rt = float(r_tree_full.subs(N, N_val))
    rbr = float(r_real.subs(N, N_val))
    rbf = float(r_full.subs(N, N_val))
    print(f"{f'SU({N_val})':>8s} | {rt:14.8f} | {rbr:16.8f} | {rbf:16.8f} | {(rbf - rt)*100:+14.2f}%")
lim_r = float(sp.limit(r_real, N, sp.oo))
lim_f = float(sp.limit(r_full, N, sp.oo))
print(f"{'SU(inf)':>8s} | {'1.00000000':>14s} | {lim_r:16.8f} | {lim_f:16.8f} | {(lim_f - 1.0)*100:+14.2f}%")
print("\nExact SU(4) fractions:")
print("  r_Bianchi_real(4) =", r_real.subs(N, 4))
print("  r_Bianchi_full(4) =", r_full.subs(N, 4))
