module

public import gromov.lorentz.statement
public import gromov.lorentz.algebraic
public import gromov.lorentz.pseudo77
public import gromov.lorentz.nash_sig
public import gromov.lorentz.openness_sig
public import gromov.lorentz.lifting_sig
public import gromov.lorentz.rigidity_sig
public import gromov.lorentz.signature
public import gromov.lorentz.lorentzian_lifting
public import gromov.lorentz.splitting
public import gromov.lorentz.whitney

@[expose] public section

/-!
Root module for `lorentzian-lifting` (`Gromov.Lorentz`), collecting all formalized results for:
1. Global algebraic embeddings into ℝ^{q, q} (Gromov p. 38 Remark (b), q > s_n, including
   4D Lorentzian spacetimes into ℝ^{11, 11}) and flat pseudo-Euclidean extensions of
   Gromov 77 (infinitesimal inversion + sharp threshold), De Leo smooth openness,
   parametric short lifting, and Cartan rigidity (76, local + global) to ℝ^{q₊, q₋}.
2. Lorentzian lifting in 11 dimensions (`n = 4, ℝ^{10, 1}`) and arbitrary signatures ℝ^{q₊, q₋},
   plus clean tangent variation splitting (`V = R_X (L_X V) + (V - R_X (L_X V))`) with
   support preservation and two-sided short-time nonlinear integration (`HasDerivAt`).
-/
