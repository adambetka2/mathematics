# Global Algebraic Embeddings, Pseudo-Euclidean Extensions, and Lorentzian Lifting

[Statements](lean/gromov/lorentz/statement.lean) · [Statement Audit](lean/statement_audit.lean) · [Root Module](lean/gromov/lorentz.lean) · [Axiom Audit](lean/gromov/lorentz/audit.lean)

The algebraic construction gives a global embedding. The lifting theorem starts with a regular immersion and treats supported metric changes.

## Checked results

| Result | Lean entry point | Scope |
| --- | --- | --- |
| Global algebraic embeddings into $\mathbb{R}^{q, q}$ ($q > s_n$) | [`global_algebraic_embedding`](lean/gromov/lorentz/algebraic.lean) | Gromov p. 38 Remark (b): $F(g) = (f + R_f(g - \Phi(f)),\, R_f(g - \Phi(f)))$ is a global smooth isometric immersion (and proper embedding whenever $f$ is a proper embedding) for every smooth manifold $M$ and symmetric 2-tensor $g$. |
| 4D Lorentzian spacetimes into $\mathbb{R}^{11, 11}$ | [`spacetime_4d_algebraic_embedding`](lean/gromov/lorentz/algebraic.lean) | The [4D statement](lean/gromov/lorentz/statement.lean#L209) assumes a proper embedding into $\mathbb R^{11}$. It realizes each smooth spacetime metric by a proper embedding into the 22-dimensional split target. |
| Sharp infinitesimal threshold in $\mathbb{R}^{q_+, q_-}$ | [`sharp_obstruction_pseudo_euclidean`](lean/gromov/lorentz/pseudo77.lean) | Extends Gromov 77 infinitesimal inversion and sharp obstruction to constant indefinite signature targets $\mathbb{R}^{q_+, q_-}$ at $q_+ + q_- \lessgtr s_n$. |
| Smooth openness & parametric lifting in $\mathbb{R}^{q_+, q_-}$ | [`parametric_pseudo_euclidean`](lean/gromov/lorentz/lifting_sig.lean) | Extends De Leo smooth openness and compact-parameter short lifting (`LiftingSig`, `OpennessSig`, `NashSig`) to arbitrary indefinite targets $\mathbb{R}^{q_+, q_-}$ with $q_+ + q_- > s_n$. |
| Cartan rigidity (76) in $\mathbb{R}^{q_+, q_-}$ | [`cartan76_pseudo_euclidean`](lean/gromov/lorentz/rigidity_sig.lean) | Extends local and global Cartan rigidity to $\mathbb{R}^{q_+, q_-}$ for $q_+ + q_- < s_n$ (`RigiditySig`). |
| Stable parametric Lorentzian lifting | [`lorentzian_lifting`](lean/gromov/lorentz/lorentzian_lifting.lean) | Stable compact-parameter short lifting for regular Lorentzian/pseudo-Riemannian metric families into $\mathbb{R}^{q_+, q_-}$ ($q_+ + q_- > s_n$, cf. arXiv:1311.6203). |
| 11D Lorentzian lifting ($n = 4, \mathbb{R}^{10, 1}$) | [`lorentzian_lifting_11d`](lean/gromov/lorentz/lorentzian_lifting.lean) | [Short lifting](lean/gromov/lorentz/statement.lean#L318) of compactly supported metric changes from regular 4D Lorentzian immersions in $\mathbb R^{10,1}$, uniformly over compact parameter families. |
| Tangent variation splitting & integration | [`lorentzian_splitting_and_integration`](lean/gromov/lorentz/splitting.lean) | Clean direct-sum decomposition $V = R_X (L_X V) + (V - R_X (L_X V))$ into metric-evolving lifts and metric-preserving isometric bendings with support preservation and two-sided nonlinear short-time integration (`HasDerivAt`). |

## Verification

Run `./verify.sh lorentz` from `math/`.
