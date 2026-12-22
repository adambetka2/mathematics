# One renormalization step for 4D SU(2) at weak coupling

Statements called *theorem* are proved in Lean for every lattice size, with the standard axioms only. Everything called *computed* is a floating-point calculation or a simulation and proves nothing. No gap is proved here at weak coupling.

**Setting.** The fine lattice has twice the side of the coarse one. `E_V` is the Wilson measure at coupling β with the coarse field `V` fixed. An observable is *invariant* if gauge transformations that equal 1 at the coarse corners leave it unchanged. `V` has *conditional gap* γ if every smooth invariant `f` satisfies `Var_V f ≤ γ⁻¹ E_V|∇f|²`.

## Averaged coarse links

**Definition.** Let `X` be a coarse corner and `μ` a direction. For each of the 8 offsets `y ∈ {0,1}⁴` with `y_μ = 0` walk from `X` to `X + y` along increasing directions, go two links in direction `μ`, and walk back to `X + 2μ`. Let `M_μ(X)` be the mean of the 8 products. The coarse link is drawn with density proportional to `exp(λ ½tr(V⁻¹M))` and normalized for each `U`, so the action with `V` fixed is

```math
S_V(U)=\beta\sum_P\bigl(1-\tfrac12\mathop{\mathrm{tr}}P\bigr)-\lambda\sum_c\tfrac12\mathop{\mathrm{tr}}(V_c^{-1}M_c)+\sum_c\log\frac{2I_1(\lambda|M_c|)}{\lambda|M_c|}.
```

It replaces the product of two links on one line, which cannot be used repeatedly.

**Computed: firmness.** At very large β the step is a Gaussian calculation ([code](../../experiments/repeated_blocking.py)). With `λ = 12β` the smallest stiffness of the fine links at steps 1, 2 and 3, in units of the first β, is 0.587, 0.236, 0.104 for the single line and 0.861 at all three steps for the average.

**Computed: settling rate for SU(2)** ([one step](../../experiments/averaged_step.py), [repeated](../../experiments/repeated_step.py)). Side 4, first with `V` flat, then with `V` blocked from a thermal field. The action after each step is fitted to its measured force by six kinds of loops.

| coarse link | start | step 1 | step 2 | step 3 |
|---|---|---|---|---|
| single line | β = 15 | 6.7, 5.9 to 6.4 | 1.3, 0.5 to 0.8 | not run |
| single line | β = 8 | 2.6, 1.7 to 2.0 | −0.2, −0.8 to −0.9 | not run |
| average | β = 15 | 10.2, 10.7 | 11.0, 12.7 | 11.1, 12.3 |
| average | β = 8 | 4.1, 4.6 | 4.3, 5.0 | 4.0, 4.5 |

With the average and `V` flat, step 1 gives 1.5 and 0.5 at β = 5 and 3.85. The table turns the perturbation along with the field by half the angle of each move. The box inequality below uses fixed frames instead. With fixed frames, the average and `V` flat, step 1 gives 11.2, 5.1 and 1.5 at β = 15, 8 and 3.85, so the table is on the low side by about 1. The fits leave out 4% and 6% of the force and overstate the coupling of smooth fields, 17.0 and 17.7 where at most 15 is expected, and 9.4 and 9.8 where at most 8 is expected. So the rates at steps 2 and 3 are too high. These are single runs without boxes.

## One box decides the step

**Theorem** ([`frozen_invariant_box_gap`](../../lean/MassGap/WeakCoupling/InvariantBox.lean)). Let `S` be a smooth action that is invariant under gauge transformations equal to 1 on a set `C` of sites, `K = ∇²S`, and `turn U v x` the divergence of `v` at the site `x`, transported by `U`. Take finitely many boxes `a` with weights `w_a ≥ 0`, `Σ_a w_a = 1` on every link, and continuous forms `H_a` with

```math
\sum_aH_a(v,v)\le K(v,v)+s\sum_{x\notin C}|\mathrm{turn}\,U\,v\,x|^2\qquad\text{for all }U,v .
```

Suppose that for each box, with all links outside a finite set frozen at an arbitrary field, all smooth families `f_j` satisfy

```math
\kappa\Bigl\langle\sum_jw_a(j)f_j^2\Bigr\rangle\le\Bigl\langle\delta\sum_jw_a(j)|\nabla_{\text{near}}f_j|^2+H_a(f,f)\Bigr\rangle .
```

If `0 ≤ δ ≤ 1` and `2(1−δ) + κ > 0`, every differentiable invariant `F` satisfies `Var F ≤ (2(1−δ)+κ)⁻¹⟨|∇F|²⟩`. The theorem does not mention the coarse link, so it applies to the averaged one.

*Proof.* With `v = ∇u` the Bochner identity reads `∫(Lu)²e^{-S} = ∫(K(v,v) + Σ_{ij}(X_iX_ju)²)e^{-S}` ([`second_order_identity`](../../lean/MassGap/WeakCoupling/BoxCriterion.lean)). Keep the share `δ` of the last sum. The rest is at least `2(1−δ)|v|²`. Distribute what remains over the boxes. The term with `s` costs nothing: averaging over gauge transformations commutes with the generator, so `Lu = F − ⟨F⟩` can be solved approximately by invariant `u` ([`generator_gaugeMean`](../../lean/MassGap/WeakCoupling/GaugeAverage.lean)), and the gradient of an invariant function has zero divergence off `C` ([`turn_gradient`](../../lean/MassGap/WeakCoupling/GaugeDivergence.lean)).

**Not proved.** The box inequality for the averaged action, at any coupling. Until it is, this theorem gives no gap.

**Large β** ([`resting_points_gap`](../../lean/MassGap/WeakCoupling/RestingPoints.lean), [`uniform_resting_points_gap`](../../lean/MassGap/WeakCoupling/UniformCoupling.lean)). For an action `βS₀` the box inequality holds for all `β ≥ β₀` if at every field where the force on the free links vanishes there is a projector `P` with `c₀|v|² ≤ H_a(v,v) − δ tr(P∇²S₀)|v|²`. If all boxes are copies of one box, `β₀` does not depend on the lattice. It comes from compactness and has no explicit value ([`patched_escape`](../../lean/MassGap/WeakCoupling/PatchedEscape.lean), [`box_of_resting_points`](../../lean/MassGap/WeakCoupling/LargeCoupling.lean)).

## Integrating links that share no plaquette

**Theorem** ([`isolated_stage_gap`](../../lean/MassGap/WeakCoupling/IsolatedStage.lean)). Let `I` be a set of links such that no plaquette contains two of them. Freeze all other links at any field `U`, and let `G_e` be the sum of the six staples of `e ∈ I`. Then for every `β ≥ 0` and every differentiable `F`, under the Wilson measure for the links in `I`

```math
\mathop{\mathrm{Var}}F\le\Bigl\langle\sum_{e\in I}\frac{|\nabla_eF|^2}{\tfrac12+\tfrac{\beta}{5}|G_e|}\Bigr\rangle .
```

There is no condition on `U`, `β` or the volume. On a lattice with even sides one eighth of all links form such a set ([`parityStage_card`](../../lean/MassGap/WeakCoupling/ParityStage.lean)).

*Proof.* The links of `I` are independent, with densities `exp(β⟨u, G_e⟩)`. Write `k = β|G_e|` and let `x` be the cosine of the angle between the link and its field. Follow the force with strength `(1−x)/2` ([`weighted_certificate_gap`](../../lean/MassGap/WeakCoupling/WeightedCertificate.lean)). The claim becomes

```math
1+k\bigl(x^2+\tfrac x4-\tfrac14\bigr)+\tfrac{k^2}{8}(1-x^2)^2\ \ge\ \tfrac12+\tfrac k5 ,
```

and the difference of the two sides is `½(k(1−x²)/2 − 1)² + k(½(x+¼)² + 3/160)`.

This is the easiest part of a block step and says nothing about the other links.

## Earlier results for the single line

These theorems use the product of two links on one line and assume a conditional gap that is not proved.

- **Coarse gradient** ([`coarse_gradient_le`](../../lean/MassGap/WeakCoupling/CoarseGradient.lean)). If `V` has conditional gap γ, then `Σ_e|∂_{V_e}E_VF|² ≤ (1 + 72β/γ)² E_V|∇F|²`. Move each coarse link and follow it with the second fine link. The remaining force has gradient at most `72β` ([`residual_gradient_le`](../../lean/MassGap/WeakCoupling/LinkFlux.lean)).
- **One step** ([`scale_step`](../../lean/MassGap/WeakCoupling/ScaleStep.lean)). If every `V` has conditional gap γ and the blocked measure satisfies a Poincaré inequality with constant `C`, the Wilson measure satisfies one with constant `1/γ + (1 + 72β/γ)²C`.
- **Some backgrounds are soft** ([`colour_rigidity`](../../lean/MassGap/WeakCoupling/ColourRotation.lean)). If every link of `V` is ±1 and `V` has conditional gap γ, each colour component of a plaquette based at a coarse corner has second moment at most `12/γ`. A [computation](../../experiments/frustrated_background.py) of the minimum with every coarse plaquette equal to −1 finds three directions without restoring force ([data](../../data/frustrated_background.txt)). So a gap of order β for every `V` is not expected, and rough regions of `V` have to be treated as rare.

## Tools

- **Curvature with a corrector** ([`noise_cancelled_identity`](../../lean/MassGap/WeakCoupling/NoiseCancellation.lean), [`rare_curvature_mean_gap`](../../lean/MassGap/WeakCoupling/SpectralGap.lean), [`local_certificate_gap`](../../lean/MassGap/WeakCoupling/LocalCertificate.lean)). Bochner identities with a free matrix field that cancels the first-order noise of `K`, and gap bounds from pointwise inequalities. No choice that satisfies the inequalities for the Wilson action is known.
- **Density** ([`poisson_density`](../../lean/MassGap/WeakCoupling/PoissonDensity.lean)). Functions `Lu` with smooth `u` are dense among the functions of mean zero.
- **Loop actions with small couplings** ([`loop_variance_le`](../../lean/MassGap/WeakCoupling/LoopActionGap.lean)). For an action `Σ_i c_i ½tr(U_{w_i})` in which no word uses a link twice, `Σ_{i∋e}|c_i|(|w_i|−1) ≤ 4γ < 4` for every link gives `Var F ≤ (1−γ)⁻¹ Σ_e E(F − E[F | other links])²`. For the plain Wilson action in four dimensions this is `β < 2/9`.
- **Rare rough spots** ([`mean_decay`](../../lean/MassGap/WeakCoupling/RoughSpots.lean)). If one step of influence is at most `θ + K 1_B`, `P(A ⊆ B) ≤ ε^{|A|}` and every site has at most `D` neighbours, the mean influence over distance `d` is at most `q^d/(1−q)` with `q = D(θ + Kε) < 1`. The one-step rule is not proved for the Wilson measure.
