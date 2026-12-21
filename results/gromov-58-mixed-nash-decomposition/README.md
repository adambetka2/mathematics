# 18. G58, mixed Nash decomposition

Source — [G58, mixed Nash decomposition](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=50)

## Target from the shortlist

**Near obstruction.** With $a$ weighted and $b$ ordinary summands, $2a+b<s$ fails by jet counting. At equality the [Spencer argument](../gromov-higher-order-pde/lean/higher_order_pde/engine/spencer_bound.lean) should exclude differential inversion via translation of a potential. This does not exclude existence at equality.

## Statement check

Gromov p. 50, questions 57–58, uses one arbitrary smooth weight per
weighted potential and unit weights on the ordinary terms. Thus there
are a+b potentials and a variable weights. The first a potentials use
distinct weights. The other b have zero variation in their weights.
The two tests below concern full jet images and finite-order linear
differential right inverses on an open chart. Neither assumes global
existence from the dimension count. The project already treats the ordinary
and conformal operators. A public Lean search for mixed Nash decomposition
and the Spencer obstruction found no matching theorem.

## Result

[Obstruction proof](lean/mixed_decomposition/proof.lean), [sharp sufficiency constructions](lean/mixed_decomposition/sufficiency.lean), and [audit](lean/mixed_decomposition/audit.lean) establish both the obstructions and sharp positive sufficiency theorems:

- **Jet-image lower bound (`count`, `smooth_count`):** A sufficiently large rectangular jet image with nonempty interior requires `2a + b ≥ s`, both for unrestricted formal jets and for actual smooth maps on an arbitrary open chart.
- **Spencer differential-inversion obstruction (`gromov58`, `strict_assignment`):** A finite-order smooth linear differential right inverse of the linearized decomposition requires `2a + b > s` (also allowing groups of potentials sharing one scalar weight).
- **Exact characterization in dimension `n = 2` (`gromov58_iff_dim2`):** For every `(a, b) : ℕ × ℕ`, a finite-order smooth linear differential right inverse `Inverse p (assign a b) w z` exists on some open chart `O ⊂ ℝ²` **if and only if** `3 < 2a + b` (`symDim 2 2 < 2a + b`). All three minimal boundary pairs `(2, 0)`, `(1, 2)`, and `(0, 4)` are realized explicitly on the open positive chart `{1 + x₀ x₁ > 0}` with strictly positive weights (`gromov58_inverse_dim2_a2_b0`, `gromov58_inverse_dim2_a1_b2`, `gromov58_inverse_dim2_a0_b4`).
- **All-dimension sufficiency (`gromov58_exact_nonlinear_a_ge_s`, `gromov58_zero_order_a_ge_s`, `gromov58_inverse_s_minus_one`):** For every `n ≥ 1` and `a ≥ s`, every smooth symmetric 2-tensor is realized *nonlinearly* with fixed linear potentials and smooth weights and `Inverse` holds at differential order zero; for every `n ≥ 2` and `a ≥ s - 1`, `Inverse` holds strictly below `a = s` with strictly positive weights.
- **Nonlinear realization at exact equality `n = 2, a = 1, b = 1` (`gromov58_nonlinear_equality_dim2_warped`):** Demonstrates that although `gromov58` rules out differential inversion at `2a + b = 3 = s`, smooth 2D warped / geodesic-normal metrics `u'(x₀)² dx₀² + w(x) dx₁²` are realized nonlinearly at `a = 1, b = 1`.
