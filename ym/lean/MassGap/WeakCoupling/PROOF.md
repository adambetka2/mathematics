# One renormalization step for 4D SU(2) at weak coupling

21 December 2026. All statements below are proved in Lean for every lattice size, with the standard axioms only.

**Setting.** The fine lattice has twice the side of the coarse one. A coarse link is the product `V = U₁U₂` of two consecutive fine links, held in place by a weight `exp(λ · ½ tr(V⁻¹U₁U₂))`. `E_V` is the Wilson measure at coupling β with the coarse field `V` fixed. An observable is *invariant* if gauge transformations that equal 1 at the coarse corners leave it unchanged.

**The one hypothesis.** `ConditionalGap β λ V γ` says that every smooth invariant `f` satisfies `Var_V f ≤ γ⁻¹ E_V|∇f|²`.

## The coarse gradient

**Theorem** ([`coarse_gradient_le`](CoarseGradient.lean)). If `V` has conditional gap γ, then for every smooth invariant `F`

$$\sum_{e}\bigl|\partial_{V_e} E_V F\bigr|^2\le\Bigl(1+\frac{72\beta}{\gamma}\Bigr)^2E_V|\nabla F|^2 .$$

`V` is arbitrary. All coarse links move together and the constant does not depend on their number.

*Proof.* Move each coarse link by `ξ_e` and follow it with the second fine link `U₂` only. The pinning weight depends on `V⁻¹U₁U₂`, so its change cancels exactly. This flux has energy `|ξ|²`. What is left is the residual `r = Σ ξ_e · (Wilson force on U₂)`.

1. *The gap applies to r.* The second fine link ends at a coarse corner, where the allowed gauge transformations equal 1. Hence `r` is invariant ([`residual_invariant`](LinkFlux.lean)).
2. *The gradient of r is bounded.* A plaquette trace is linear in each of its links, so a derivative of a trace is again a trace with one unit quaternion inserted, and is at most 1 ([`LinearIn.hasDeriv`](PlaquetteDerivatives.lean)). A link lies in at most 6 plaquettes, a plaquette has 4 links and there are 3 colours. Schur's test gives `|∇r|² ≤ (72β)²|ξ|²` at every configuration ([`residual_gradient_le`](LinkFlux.lean)).
3. Therefore `Var_V r ≤ (72β)²|ξ|²/γ`. Integration by parts and Cauchy–Schwarz give the bound for each `ξ`. Taking `ξ` equal to the gradient itself gives the theorem.

## The step on the Wilson measure

**Theorem** ([`scale_step`](ScaleStep.lean)). Suppose every `V` has conditional gap γ and the blocked measure on the coarse lattice satisfies a Poincaré inequality with constant `C` for gauge-invariant functions. Then for every smooth gauge-invariant `F`

$$\operatorname{Var}_\beta F\le\Bigl(\frac1\gamma+\Bigl(1+\frac{72\beta}{\gamma}\Bigr)^2C\Bigr)\langle|\nabla F|^2\rangle_\beta .$$

*Proof.* The total variance is the mean of `Var_V F` plus the variance of `V ↦ E_V F`. The gap bounds the first term. The function `E_V F` is smooth and gauge invariant on the coarse lattice, so the coarse inequality and the previous theorem bound the second.

## The hypothesis fails at order β on some backgrounds

**Theorem** ([`colour_rigidity`](ColourRotation.lean)). Let every link of `V` be central, that is ±1. If `V` has conditional gap γ, then each colour component of each plaquette `P` based at a coarse corner satisfies `E_V[(Im_a P)²] ≤ 12/γ`.

*Proof.* A central `V` is unchanged by a global colour rotation, so `E_V` is too. Rotation by a unit quaternion orthogonal to `a` flips the sign of `Im_a P`, so its mean is 0 and its second moment is its variance. Its gradient is at most 12 in square.

**Consequence, argued on paper and not in Lean.** The theorem covers the plaquette whose base point is the corner. The other three plaquettes of a coarse square touch a corner too, and the same argument applies after moving the base point. Take `V` with every coarse plaquette equal to −1. The four fine plaquettes inside a coarse one then multiply to about −1. If γ grew like β, those four would all approach ±1, so one of them would approach −1 and cost energy 2. Spreading the angle costs less. In the computed minimum the fine plaquettes average 0.0626, which is 6.0 for the 96 plaquettes of a cell, against 12 for the alternative. The [computation](../../../experiments/frustrated_background.py) finds three directions with zero restoring force there for SU(2) and none for U(1) ([data](../../../data/frustrated-background.txt)).

So `scale_step` is correct but its hypothesis cannot hold for all `V` with γ of order β. The next version has to ask for the gap only near flat `V` and handle the rare rough regions locally.

## What this does not give

- No conditional gap is proved here at large β.
- The constant is not `4 − c/β`. A finite number of steps does not need that. An infinite chain does.
- The argument for the first two theorems uses nothing specific to SU(2), so the same step should hold for U(1). This was not formalized. These theorems therefore do not separate the groups. The separation has to come from the flow of the coupling.
