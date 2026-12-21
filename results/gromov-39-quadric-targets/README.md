# 13. G39, other algebraic targets

Source — [G39, other algebraic targets](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=39)

## Target from the shortlist

**Direct example.** Compose a split-space polynomial solution with the horosphere inclusion into a nonflat quadric. See [proof note F](../../docs/plan/targets.md). Determine which targets work without containing such a flat slice.

## Statement check

Gromov p. 39, item 39, asks for algebraic targets beyond split vector
spaces. The requested example is a unit quadric in a split space. We use
the isometric convention Q(a,b) = sum of a_i b_i, with one additional
hyperbolic pair. The construction keeps the source coordinates, including
when the prescribed polynomial tensor degenerates. We state equality on
every tangent vector, which determines a symmetric bilinear metric.
A public Lean search for algebraic pseudo-Riemannian immersions into
quadrics on 20 December 2026 found no match. A horosphere is a standard
construction and the result is an example, not a classification.

## Result

[Lean proof](lean/quadrics/proof.lean), [extensions](lean/quadrics/extensions.lean), and [audit](lean/quadrics/audit.lean) verify:

1. **Horosphere polynomial immersion (`gromov39_quadric` & `sharp_quadric_polynomial_immersion`):** Every polynomial quadratic differential form on `ℝ^n` admits a polynomial isometric immersion into a unit split quadric with a global coordinate left inverse and injective differential everywhere; `sharp_quadric_polynomial_immersion` improves the target dimension from `1 + n + 3 n^2` down to the sharp order-zero count `1 + n + n(n+1)/2` hyperbolic pairs.
2. **Formalized second fundamental form, Gauss curvature, and genuine nonflatness (`quadric_curve_first_second_deriv`, `quadricR_sectional_const_one`, `quadric_nonflat_at_every_point`):** Along every `C²` curve on the unit split quadric, `QBil (γ t) (γ' t) = 0` and `QBil (γ t) (γ'' t) = -QBil (γ' t) (γ' t)`. The induced Gauss curvature tensor `quadricR` satisfies all algebraic Riemann symmetries, has constant sectional curvature `K ≡ 1`, and is nonzero on an explicit tangent 2-plane at *every* point whenever `|ι| ≥ 2`.
3. **Complete polynomial obstruction for positive-definite quadrics without flat slices (`definite_quadric_no_affine_line`, `no_nonconstant_poly_into_definite_quadric`, `no_poly_immersion_into_definite_quadric`):** Every positive-definite quadric / sphere `∑ c_k y_k^2 = 1` (`c_k > 0`) contains no affine line, and every polynomial map `ℝ^n → Q` is constant (so no polynomial immersion exists for `n ≥ 1`).
4. **Curved target with no affine lines that strictly beats Euclidean space (`hyperbolic_no_affine_line`, `hyperbolic_warped_poly_immersion`, `euclidean_no_poly_warped_immersion`):** Hyperbolic space `ℍ^3 = {y_0^2 - y_1^2 - y_2^2 - y_3^2 = 1}` contains no affine line, yet admits an explicit non-horosphere degree-4 polynomial isometric immersion of the curved warped metric `dx^2 + (1 + x^2)^2 dy^2` — a positive-definite polynomial metric that admits *no* polynomial isometric immersion into any Euclidean space `ℝ^m`.
