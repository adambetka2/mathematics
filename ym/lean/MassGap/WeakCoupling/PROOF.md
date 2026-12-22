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

## Loop actions with small couplings

**Theorem** ([`loop_variance_le`](LoopActionGap.lean)). Let `E` be any finite set of links and let the action be a finite sum of closed loops or open words, `S(U) = Σ_i c_i · ½ tr(U_{w_i})`, where no word uses a link twice. Suppose that for every link `e`

$$\sum_{i:\ e\in w_i}|c_i|\,(|w_i|-1)\le 4\gamma,\qquad \gamma<1 .$$

Then for every Lipschitz function `F` of the links, with `E` the average in the measure `e^{S}` times Haar measure,

$$\operatorname{Var}F\le\frac1{1-\gamma}\sum_{e}\mathbb E\bigl(F-\mathbb E[F\mid \text{all links except }e]\bigr)^2 .$$

The constant depends on `γ` only, not on the number of links. This is a spectral gap of at least `1 − γ` for the dynamics that resamples each link at rate 1.

*Proof.* The action is linear in each link: `S = ⟨U_e, A_e⟩ +` a term without `U_e` ([`loop_linear`](LoopActionGap.lean)). Changing another link `d` moves `A_e` by at most the change of `U_d` times the total coupling of the words that contain both ([`loopAction_linear`](LoopActionGap.lean)). The law of `U_e` given the rest depends on `A_e` with Lipschitz constant ¼ in transport distance, so resampling `e` passes on at most a quarter of that ([`cond_isLip`](LoopActionGap.lean)). The row sums are at most `γ < 1`, and the contraction argument for heat-bath dynamics gives the inequality ([`variance_le`](LoopActionGap.lean)).

**In four dimensions** the condition reads `18|c_plaquette| + 90|c_rectangle| + 360|c_chair| + 120|c_twist| + 84|c_{2×2}| < 4`. For the plain Wilson action this is `β < 2/9`.

**What it does not cover.** Terms that use a link twice, such as the adjoint plaquette. It is also a statement about resampling single links and not about the transfer operator, so it bounds the coarse theory in [`scale_step`](ScaleStep.lean) and does not give a mass gap by itself.

## Rare rough spots

**Theorem** ([`mean_decay`](RoughSpots.lean)). Fix a target site `y`. Let `I(S, x) ≥ 0` measure how much site `x` can still influence `y` while the sites in `S` are free, with `I(S, y) ≤ 1`. Suppose

1. *one step:* for `x ∉ S`, `x ≠ y`,
$$I(S,x)\le\sum_{z\in S,\ z\sim x}\bigl(\theta+K\,1_B(z)\bigr)\,I(S\setminus z,\,z);$$
2. *rough spots are rare:* the random set `B` satisfies `P(A ⊆ B) ≤ ε^{|A|}` for every finite `A`. Independence is not needed;
3. every site has at most `D` neighbours and `q = D(θ + Kε) < 1`.

Then the average over `B` of `I(S, x)` is at most `q^d / (1 − q)`, where `d` is the number of steps from `x` to `y`.

*Proof.* Apply rule 1 repeatedly. Each step removes the visited site from `S`, so `I` is at most a sum over self-avoiding paths of the product of `θ + K 1_B` along the path ([`influence_le_walks`](RoughSpots.lean)). Expand each product over the subsets of the path and average with rule 2: a path of length `n` contributes at most `(θ + Kε)^n` ([`mean_prod_le`](RoughSpots.lean)). There are at most `D^n` paths of length `n`, and none shorter than `d`.

`K` may be any nonnegative number, and `I` may be measured in any distance. For blocks coupled by plaquettes `D = 32` (8 faces and 24 edges), so the condition is `θ + Kε < 1/32`. If only faces mattered it would be `1/8`, and with all touching blocks `1/80`.

**Not proved here.** Rule 1 for the Wilson measure with the coarse field fixed. If `I` is a worst case over the fine field outside `S`, then rough fine fields have to be marked in `B` as well, and rule 2 has to be proved for them.

## Large links cost energy

**Theorem** ([`energy_controls_links`](BlockEnergy.lean)). Fix the block tree gauge and let `size(g)² = 2(1 − ½ tr g)`. For every fine field `W` and every coarse field `V`, the sum of `size²` over all links, measured from 1 inside a block and from `V` between blocks, is at most `4147200` times the sum of `size²` over all plaquettes and pins.

*Proof.* Move a link towards the tree one coordinate at a time. Each move changes it by one plaquette, and at most three moves are needed. A link between blocks ends on the straight coarse line, where the pin controls it. The constant is crude.

## Cancelling the noise in the curvature

Let `S` be a smooth action, `K = ∇²S` the symmetrized second derivative and `L` the generator, so that `∫(Lu)² e^{-S}` controls the gap. The usual argument needs `2 + K > 0` at every field, and thermal noise destroys that at moderate β.

**Theorem** ([`noise_cancelled_identity`](NoiseCancellation.lean)). For every field of matrices `M_{ijk}`, symmetric in `j, k`, and every smooth `u` with gradient `v`

$$\int (Lu)^2e^{-S}=\int\Bigl(R_M(v)+\sum_{ij}\bigl(D^s_{ij}+(Mv)^s_{ij}\bigr)^2\Bigr)e^{-S},$$

$$R_M(v)=2|v|^2+K(v,v)+(\operatorname{div}M-\nabla S\cdot M)(v,v)+t(v)\cdot Mv-|(Mv)^s|^2 .$$

Here `D^s` is the symmetrized second derivative of `u`, `t(v)` the commutator term of SU(2), and `s` the symmetric part in `i, j`.

*Proof.* Integrate `∂_i(v_j v_k) M_{ijk}` by parts, add it to the Bochner identity and complete the square.

With `M = c∇K` ([`explicit_gap`](ExplicitCorrector.lean)) every term is an explicit function of nearby links. The term `−∇S·M` cancels the first order of the noise in `K`.

**Theorem** ([`rare_curvature_mean_gap`](SpectralGap.lean)). Let `δ < 1`, `σ < ρ`, and let `N_j ≥ 0` be continuous penalties. Suppose

1. *curvature:* `ρ|v|² − Σ_j N_j v_j² ≤ R_M(v) − 2δ|v|² − δ/(1−δ) |(Mv)^s|²` for every field and every `v`;
2. *rare spots:* `∫ N_j f² e^{-S} ≤ δ ∫ |∇f|² e^{-S} + σ ∫ f² e^{-S}` for every link direction `j` and every smooth `f`.

Then `∫ (F − m)² e^{-S} ≤ (ρ − σ)^{-1} ∫ |∇F|² e^{-S}` for every differentiable `F`, where `m` is the mean of `F` in the measure `e^{-S}`. No constant depends on the volume.

*Proof.* Keep the share `δ` of the squared term. It contains `δ Σ_j |∇v_j|²`, which pays for the penalties by assumption 2 applied to `f = v_j`. This gives `(ρ − σ) ∫ |∇u|² e^{-S} ≤ ∫ (Lu)² e^{-S}` for smooth `u` ([`rare_curvature_energy`](RareCurvature.lean)). Functions of the form `Lu` are dense among the functions of mean zero ([`poisson_density`](PoissonDensity.lean)), so approximate `F − m` by them.

For the density, take `u = e^{S/2} p` with `p` a polynomial in the link coordinates. Then `Lu = e^{S/2}(−Δ + V)p` with `V` bounded, and `Δ` preserves the polynomials of each degree. A function orthogonal to all of these has zero gradient after multiplication by `e^{S/2}`, and is constant because three axis rotations generate SU(2) ([`EulerAngles`](EulerAngles.lean)).

**Theorem** ([`local_certificate_gap`](LocalCertificate.lean)). Assumption 2 can be replaced by a pointwise one. For each link direction `j` choose any smooth vector field `Y_j` and put `E_j = div Y_j − ∇S·Y_j − |Y_j|²`. If `0 ≤ δ < 1` and

$$\rho|v|^2\le R_M(v)-2\delta|v|^2-\frac{\delta}{1-\delta}|(Mv)^s|^2+\delta\sum_jE_j\,v_j^2\qquad\text{for every field and every }v,$$

then the variance bound holds with constant `1/ρ`. This is a single inequality between explicit functions, with no integral and no test function in it.

*Proof.* Expanding `∫ |∇f + f Y_j|² e^{-S} ≥ 0` and integrating by parts gives `∫ E_j f² e^{-S} ≤ ∫ |∇f|² e^{-S}` ([`escape_le_energy`](LocalCertificate.lean)). So `N_j = δ E_j` satisfies assumption 2 with `σ = 0`.

**Not proved.** The inequality above, or assumptions 1 and 2, for the Wilson action. No choice of `M` and `Y_j` is known that satisfies it. Until one is, this is a conditional statement and not a gap for the lattice theory.

**Numerical test, not a proof** ([script](../../../experiments/slice_curvature.py), [data](../../../data/slice-curvature.txt)). Free the spatial links of one time slice and freeze the rest. The slices then decouple, each is a three-dimensional SU(2) model in the field of its neighbours, and its flat stiffness is 2β. The table gives the lowest curvature found on thermal fields with `c = 0.1` on 16³ slices, two slices per β.

| β | plain, `2 + K` | corrected, `R_M` | corrected, links at rough plaquettes held still |
|---:|---:|---:|---:|
| 15 | +12.3, +11.7 | +23.3, +23.9 | +23.3, +23.9 |
| 8 | +2.1, +1.7 | +9.8, +9.9 | +9.8, +9.9 |
| 5 | −1.8, −3.8 | +4.5, +4.1 | +4.5, +4.1 |
| 3.85 | −3.7, −4.8 | +1.8, −0.7 | +1.8, +1.2 |

These are values on sampled fields. They do not bound the curvature over all fields, and there are fields where it is negative.

**How smooth a field has to be** ([script](../../../experiments/smooth_fields.py), [data](../../../data/smooth-fields.txt)). Search for the worst field on a 4³ slice with flat neighbours and every plaquette defect `1 − ½ tr P` at most `ε`. The curvature is `β` times the number shown plus a term that does not grow with β.

| ε | plain | corrected, `c = 0.1` |
|---:|---:|---:|
| 0.10 | +0.42 | +0.95 |
| 0.15 | +0.11 | +0.57 |
| 0.20 | −0.19 | +0.33 |
| 0.25 | −0.40 | −0.23 |
| 0.35 | −0.93 | −1.13 |
| 0.50 | −1.86 | −2.47 |

So with this `M` the curvature can be positive for every field only while all defects stay below some value between 0.20 and 0.25. Beyond that, many moderately rough plaquettes acting together make it negative, not only plaquettes close to −1. At β = 8 the mean defect is about 0.10 and at β = 15 about 0.05.

**Whether a good choice can exist** ([script](../../../experiments/slice_ceiling.py), [data](../../../data/slice-ceiling.txt)). Slow the noise to a share `δ = 0.8`, let a perturbation `v` evolve along the field, and breed the copies in which it grows. A positive long-run rate means that the averaged statement behind the theorem holds for that slice. Started from thermal fields and from fields with flipped links, both give the same rate.

| β | 15 | 8 | 5 | 3.85 | 3 |
|---|---:|---:|---:|---:|---:|
| 4³ | +26.6 | +12.3 | +6.0 | +3.7 | +1.4 |
| 8³ | +26.6 | +12.1 | not run | +2.9 | +1.2 |

This is a simulation of one slice per β with thermal neighbours, not a proof. A positive rate does not guarantee that a pointwise certificate exists, because the inequality couples many components. The most general certificate of this kind is any `M` symmetric in its last two indices with `ρ|v|² ≤ R_M(v)` for every field and every `v`, and it gives the gap ρ ([`matrix_certificate_gap`](MatrixCertificate.lean)). The explicit choices tried so far, following the local force and following it along unstable directions, each fail on some fields, and there are fields on which both fail.

**A check on small patches cannot decide it** ([script](../../../experiments/patch_ceiling.py), [data](../../../data/patch-ceiling.txt)). Free only a patch of 2³ or 3³ sites and freeze everything outside. With smooth surroundings the rate is between +6.0 and +29.0 for β = 3.85, 8 and 15. With random surroundings, including random neighbour slices, it is negative for most of twelve samples at each of these β. This test puts the perturbation directly next to frozen links. The next section removes both defects.

## One box decides every volume

**Theorem** ([`frozen_box_gap`](BoxCriterion.lean)). Let `S` be a smooth action and `K = ∇²S`. Take finitely many boxes `a` with weights `w_a(j) ≥ 0` that add up to 1 for every link direction `j`, and quadratic forms `H_a` with `Σ_a H_a(v,v) ≤ K(v,v)`. For each box choose a finite set of free links. Suppose that for every box, for every field `U` on the frozen links and for all smooth `f_j`

$$\kappa\int\sum_jw_a(j)\,f_j^2\,e^{-S}\le\int\Bigl(\delta\sum_jw_a(j)\sum_{i\ \text{near}\ a}(X_if_j)^2+H_a(f,f)\Bigr)e^{-S},$$

where both integrals run over the free links only. If `0 ≤ δ ≤ 1`, then `Var F ≤ (2(1−δ) + κ)^{-1} ⟨|∇F|²⟩` for every differentiable `F`. The number of boxes does not enter.

*Proof.* With `v = ∇u` the Bochner identity reads `∫(Lu)² e^{-S} = ∫ (K(v,v) + Σ_{ij}(X_iX_ju)²) e^{-S}` ([`second_order_identity`](BoxCriterion.lean)). Keep the share `δ` of the last sum. The rest is at least `2(1−δ)|v|²`. Distribute what remains over the boxes and apply the box inequality to `f_j = v_j`. Averaging over the frozen links gives back the full integral, because Haar measure is a product ([`integral_mix`](BoxCriterion.lean)). Nothing is lost between the boxes, since each plaquette is only shared out.

**Numerical test, not a proof** ([script](../../../experiments/box_check.py), [data](../../../data/box-check.txt)). One free time slice with agreeing neighbour slices. The box has 2³ sites, each plaquette is shared equally among the boxes that contain it, and the links on one more layer of sites around the box are free as well. The table gives the lowest `2(1−δ) + κ` found with `δ = 0.8`. At β = 15 and 8 it is over 18 random surroundings, 18 with random signs, and all outside links equal to −1. At 3.85 there are 18, 3 and 1 of these. At β ≤ 3 there are 4 random surroundings and the one with all links equal to −1.

| β | 15 | 8 | 3.85 | 3 | 2.5 | 2 |
|---|---:|---:|---:|---:|---:|---:|
| lowest | +24.4 | +11.1 | +3.3 | +1.5 | +0.5 | −1.0 |

Without the extra layer the box fails. If the neighbour slices disagree by a random rotation of width 0.4 per component, the lowest values at β = 15, 8 and 3.85 are +10.0, +3.7 and −0.1. At width 0.7 the box fails at all three.

**Surroundings built to break the box** ([script](../../../experiments/box_resting_points.py), [data](../../../data/box-resting-points.txt)). For large β the rate divided by β should tend to the smallest value, over all fields at which the force on the free links vanishes, of

$$J=\lambda_{\min}(H_a)+\delta\sum_{h_i<0}|h_i|,$$

where `H_a` is taken at β = 1 and `h_i` are the eigenvalues of the second derivative of the action in the free links. A gradient search over the frozen links looks for the smallest `J`.

| free layers around the box | smallest `J` found | rate there at β = 15 | β = 8 | β = 3.85 |
|---:|---:|---:|---:|---:|
| 1 | +0.42 | +3.2 | +1.1 | −0.03 |
| 2 | +1.67 | +23.5 | +11.2 | +3.5 |

Every attack ended at a minimum of the action. The 11 saddles found with one layer have `J ≥ 19`. Those with few unstable directions have 3, 6, 12 or 15 of them, multiples of the three colours.

**Not proved.** The box inequality for the Wilson action. The attacks are searches and do not cover every field on the frozen links.

**Theorem** ([`resting_points_gap`](RestingPoints.lean)). Let the action be `βS₀` with `S₀` smooth, and take the boxes, weights and forms of the box theorem at β = 1, with `0 < δ ≤ 1`. Let `c₀ > 0`. Suppose that at every field where the force on the free links of a box vanishes there is an orthogonal projector `P` on the free directions with

$$c_0\sum_jw_a(j)v_j^2\le H_a(v,v)-\delta\,\operatorname{tr}(P\,\nabla^2S_0)\sum_jw_a(j)v_j^2\qquad\text{for all }v .$$

Then there is a `β₀` such that the gap is at least `2(1−δ) + βc₀/2` for all `β ≥ β₀`. If `P` projects onto the unstable directions and `w_a` is constant on the box, the condition is `J ≥ c₀` up to normalization.

*Proof.* A field of directions `Y = −βP∇S₀` with a constant projector gains exactly `−β tr(P∇²S₀)`, because the terms of order β² cancel ([`steer_gain`](PatchedEscape.lean)). Away from the resting points use half the force instead, which gains order β². Glue these choices with a partition `Σχ² = 1` of the space of fields. The cost of gluing is `Σ|∇χ|²`, which does not depend on β ([`patched_escape`](PatchedEscape.lean)). The space of fields is compact, so finitely many patches suffice and the gain wins for large β ([`box_of_resting_points`](LargeCoupling.lean)).

**One threshold for every lattice** ([`uniform_resting_points_gap`](UniformCoupling.lean)). If all boxes are copies of one box on a fixed small lattice, `β₀` depends only on that box, on `δ` and on `c₀`, and not on the size of the lattice. The inequality is proved field by field on the small lattice ([`pointwise_certificate`](PointwiseCertificate.lean)) and the functions in it are pulled back along the map of links ([`link_pull`](LinkPullback.lean)).

## The Wilson slice

**Theorem** ([`slice_gap_of_resting_points`](SliceGap.lean)). Take the action

$$S_0(U)=\sum_x\Bigl(\sum_{\mu<\nu\le 2}\bigl(1-\tfrac12\operatorname{tr}P_{\mu\nu}(x)\bigr)+\sum_{\mu\le 2}2\bigl(1-\tfrac12\operatorname{tr}U_\mu(x)\bigr)+2\bigl(1-\tfrac12\operatorname{tr}U_3(x)\bigr)\Bigr).$$

Each time slice is the Wilson action of a slice whose two frozen neighbour slices agree, in temporal gauge. The time links are independent single links, added so that every link is stiff. Let `1/3 < δ ≤ 1` and `c₀ > 0`, and assume the condition `SliceResting δ c₀`. Then there is one `β₀` such that for all sides `L ≥ 8`, all `T ≥ 1` and all `β ≥ β₀` the measure `e^{-βS₀}` has a gap of at least `2(1−δ) + β min(c₀, 2 min(1, 3δ−1))/2`.

`SliceResting δ c₀` is the condition at the resting points for one fixed box: a cube of 12 links with two free layers around it, in a slice of side 8. It contains no β and no lattice size. It is the only assumption.

*Proof.* One box for each site. A spatial link lies in 4 cubes and a spatial plaquette in 2, so the cubes share out the second derivative of the action exactly ([`boxes_share`](BoxPlacement.lean), [`boxes_cover`](BoxPlacement.lean)). Translation maps the box of side 8 into every larger slice without changing the force on its free links ([`placed_force`](BoxPlacement.lean)). A time link feels no force only at 1, where it is stiff, or at −1, where it has three unstable directions of the same strength, and `3δ > 1` suffices. The uniform theorem then applies.

At `U = 1` the condition holds with `c₀ = 2` ([`vacuum_resting`](SliceVacuum.lean)). The search with two layers above tests exactly this condition for `δ = 0.8`. The smallest value it found is +1.67.

**Limits.**
- `β₀` comes from compactness and has no explicit value.
- `SliceResting δ c₀` is supported by the searches above and is not proved for any `c₀ > 0`.
- Neighbour slices that disagree are not covered, and this is a statement about one stage of the block step, not a mass gap for the four-dimensional theory.
- Every link must be stiff. The weights add up to 1 for every link, so none of the box theorems applies with a positive constant to an action that leaves some links out, such as that of one slice with the frozen links listed among the variables. The remedy is to give each such link an independent weight of its own, which does not change the law of the slice.

## Integrating links that share no plaquette

**Theorem** ([`isolated_stage_gap`](IsolatedStage.lean)). Let `I` be a set of links such that no plaquette contains two of them. Freeze all other links at any field `U`. Let `G_e` be the sum of the six staples of `e ∈ I`, which depends on `U` only. Then for every `β ≥ 0` and every differentiable `F`, under the Wilson measure for the links in `I`

$$\operatorname{Var}F\le\Bigl\langle\sum_{e\in I}\frac{|\nabla_eF|^2}{\tfrac12+\tfrac{\beta}{5}|G_e|}\Bigr\rangle .$$

There is no condition on `U`, on `β` or on the volume. In particular the constant is at most 2, and it is at most `1/(½ + βg/5)` if all `|G_e| ≥ g` ([`isolated_stage_strong_variance`](IsolatedStage.lean)). Here `|G_e| ≤ 6`, with equality for aligned staples.

*Proof.* The links of `I` are independent, and each has density `exp(β⟨u, G_e⟩)`. Write `k = β|G_e|` and let `x` be the cosine of the angle between the link and its field. Follow the force on the link with strength `(1 − x)/2`. The certificate of the previous sections, with separate rates for the links ([`weighted_certificate_gap`](WeightedCertificate.lean)) and `δ = ½`, becomes

$$1+k\bigl(x^2+\tfrac x4-\tfrac14\bigr)+\tfrac{k^2}{8}(1-x^2)^2\ \ge\ \tfrac12+\tfrac k5 ,$$

and the difference of the two sides is `½(k(1−x²)/2 − 1)² + k(½(x+¼)² + 3/160)`.

**Such sets are large** ([`parityStage_card`](ParityStage.lean)). On a lattice with even sides, the links in one direction whose base point has even coordinate sum in the other three directions form such a set. It contains one eighth of all links.

**What it does not give.** This is the easiest stage of a block step. A one-link bound of 3 for every field was already in the library, and the growth with `β` and the statement for a whole stage are new. After this stage the action of the remaining links is still explicit, with a term `log(2I₁(k)/k)`, `k = β|G_e|`, for each integrated link. The next stage is no longer uniform in the surroundings. A link then sees up to six such terms, and there are values of the frozen fields in them for which the density has two equal maxima at opposite group elements. In one such example the barrier in the exponent is 0.7, 2.3 and 5.1 at β = 3.85, 8 and 15 (computed in floating point, not in Lean). A gap growing with β for all surroundings is therefore not expected there.

## One box decides the whole block step

The stages above are not needed. If all fine links together have a gap with the coarse field fixed, that is `ConditionalGap`, and the action of this measure is explicit: the Wilson action and the pins.

**Theorem** ([`conditional_gap_of_frozen_boxes`](BlockStepBox.lean)). Let `S_V` be the action of the block step, `K` its second derivative and `turn U v x` the divergence of `v` at the site `x`, transported by `U`. Cover the lattice by finitely many boxes `a` with weights `w_a ≥ 0`, `Σ_a w_a = 1` on every link, and continuous local forms `H_a`. Assume, for some `0 ≤ δ ≤ 1` and some `s`,

$$\sum_aH_a(v,v)\le K(v,v)+s\sum_{x\text{ not a corner}}|\mathrm{turn}\,U\,v\,x|^2\qquad\text{for all }U,v,$$

and for each box, with all links outside a finite set frozen at an arbitrary field, for all smooth families `f_j`

$$\kappa\Bigl\langle\sum_jw_a(j)f_j^2\Bigr\rangle\le\Bigl\langle\delta\sum_jw_a(j)|\nabla_{\text{near}}f_j|^2+H_a(f,f)\Bigr\rangle .$$

If `2(1−δ) + κ > 0`, then `V` has conditional gap `2(1−δ) + κ`. By the first theorem this bounds the coarse gradient ([`coarse_gradient_of_frozen_boxes`](BlockStepBox.lean)).

*Proof.* The term with `s` is new and costs nothing. Averaging over gauge transformations that equal 1 at the corners commutes with the generator, so the equation `Lu = F − E_VF` can be solved approximately by invariant `u` ([`generator_gaugeMean`](GaugeAverage.lean)). The gradient of an invariant function has zero divergence away from the corners ([`turn_gradient`](GaugeDivergence.lean)). The rest is the box argument ([`invariant_box_gap`](InvariantBox.lean)).

Without the term the theorem would be empty, because `K` vanishes along the gauge directions. With it, `K` on the flat field with `V = 1` and `λ = 12β` is at least `0.587β` (computed).

**Theorem, explicit boxes** ([`conditional_gap_of_sine_boxes`](SineBox.lean)). Write `K_s` for `K` with the term in `s` added. Let `w = 2n ≥ 4` be a width that fits into the lattice and put

$$p=\frac{\pi^2}{4w^2}\max(42\beta+3s,\ 24\beta+16s).$$

There is one box of width `w` for each coarse site. Suppose that for each box, with all links outside a finite set frozen at an arbitrary field, all smooth families `g_j` that vanish outside the box satisfy

$$(\kappa+p)\Bigl\langle\sum_jg_j^2\Bigr\rangle\le\Bigl\langle\delta\sum_j|\nabla_{\text{near}}g_j|^2+K_s(g,g)\Bigr\rangle .$$

If `2(1−δ) + κ > 0`, then `V` has conditional gap `2(1−δ) + κ`, for every lattice size. The first condition of the previous theorem is gone. For `s = 1.4β` the price is `p = 114.5β/w²`.

*Proof.* Take windows `χ_a`, products of sines, with `Σ_aχ_a² = 1` ([`sineWindow_one`](SineWindow.lean)), and put `f_j = g_j/χ_a`. The forms `Σ_aK_s(χ_av, χ_av)` and `K_s(v, v)` differ only through pairs of links that share a plaquette or a site, by a factor `1 − Σ_aχ_a(e)χ_a(e')` of size `1/w²`. The `3 × 3` blocks of `K` have norm at most 1 per shared plaquette, and Schur's test bounds the difference by `p` for every `U` ([`window_cut`](WindowCut.lean), [`sineWindow_row`](SineBox.lean)). Both links of a pinned pair get the same weight, so the pins do not enter and `p` does not depend on `λ`.

**Simulation of one box** ([code](../../../experiments/frozen_box.py), [data](../../../data/frozen-box.txt)). `V = 1`, `λ = 12β`, `s = 1.4β`, `δ = 0.8`, two free layers around the box, and all links beyond them frozen at random. The rate below is the long-run decay of families that vanish outside the box. It includes the part `2(1−δ)`, so `rate − p` estimates the gap.

| width | β | rate | `p` | `rate − p` |
|---|---|---|---|---|
| 12 | 15 | 10.4 | 11.9 | −1.5 |
| 16 | 15 | 8.7 | 6.7 | +2.0 |
| 16 | 8 | 3.5 | 3.6 | −0.1 |
| 20 | 8 | 3.2 | 2.3 | +0.9 |
| 20 | 5 | 1.1 | 1.4 | −0.4 |

At width 12 smooth surroundings give the same rate as random ones, at β = 15 and 8. These are single runs with two or three copies and one random surrounding each. They support the box inequality for `V = 1` at β = 15 and 8 and do not prove it. The inequality is open at every coupling of interest.

**Coarse fields that are not flat** ([code](../../../experiments/coarse_fields.py), [data](../../../data/coarse-fields.txt)). The same rate for the whole lattice without boxes, with `V` held fixed and `s = 2β`. For `V` flat it is 6.7 and 2.6 at β = 15 and 8.

| coarse field | β = 15 | β = 8 |
|---|---|---|
| blocked from thermal fields, sides 4, 6 and 8 | 5.9 to 6.4 | 1.7 to 2.0 |
| random | −3.1 to −0.6 | −2.2 to −2.1 |
| every plaquette −1 | −2.8 | −2.1 |

The thermal ones have mean plaquette defect 0.14 to 0.18 at β = 15 and 0.27 to 0.35 at β = 8, with single defects up to 1.66. So the argument can work for the fields that occur and not for all fields. A proof has to treat rough regions of `V` as rare. A negative rate means that this argument fails there, not that there is no gap.

Both together, a box with random surroundings and `V` blocked from a thermal field, one field per coupling: at β = 15 and width 16 the rate is 8.1 against `p = 6.7`, which leaves +1.4. At β = 8 and width 20 it is 2.55, still falling slightly, against `p = 2.3`, which leaves about +0.2.

**Calm states** ([code](../../../experiments/calm_blocks.py), [data](../../../data/calm-blocks.txt)). For large β the box inequality is decided by the fields with zero force. With `V = 1` every field with all links ±1 is one, so there are many. On a block of side 4 with no frozen surroundings, 128 of 128 random starts flow downhill to the flat field. For the sign patterns searched, the lowest stiffness plus 0.8 times the total of the unstable directions is at least 11.9, against 0.587 for the flat field; the lowest found has one flipped link. Rough fields with zero force that are not sign patterns, and frozen surroundings, were not searched.

## What this does not give

- No conditional gap is proved here at large β.
- The constant is not `4 − c/β`. A finite number of steps does not need that. An infinite chain does.
- The argument for the first two theorems uses nothing specific to SU(2), so the same step should hold for U(1). This was not formalized. These theorems therefore do not separate the groups. The separation has to come from the flow of the coupling.
