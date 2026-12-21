# 12. G38, universal split-signature formulas

Source — [G38, universal split-signature formulas](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=38)

## Target from the shortlist

**Direct obstruction and near construction.** Order-zero rules for positive metrics need $q_-\ge s$, $q_+\ge s+n$. Separately, the project gives a finite-derivative smooth construction at $(s+1,s+1)$. The algebraic endpoint is separate. See [proof note F](../../docs/plan/targets.md).

## Statement check

[Gromov, pp. 38–39](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=38)
discusses universal constructions in indefinite signature. We isolate the
shortlist's order-zero obstruction. A search for a public Lean proof of this
bound found no match. This does not address formulas involving derivatives.

In [the statement](lean/split_signature/statement.lean), E is tangent space and G is the metric
coefficient space of dimension s. Evaluation Q(v) on (v,v) separates symmetric
forms by polarization. At each point of an open set U of positive data,
testing all nonzero v and arbitrary metric velocities u is precisely the
first-jet test for H(x,g(x)). Indeed one can take a local affine metric field
with derivative w ↦ ℓ(w)u for any linear functional with ℓ(v)=1. Openness
keeps this field admissible locally. We allow any separating linear evaluation
family and only require two continuous derivatives.

## Result

[Lean proof](lean/split_signature/proof.lean), [sharp constructions](lean/split_signature/constructions.lean), and [audit](lean/split_signature/audit.lean) give a complete obstruction-plus-construction picture for positive-dimensional E:

1. **Order-zero obstruction (`obstruction`):** The vertical differential is injective at **every** point. Testing ±u gives orthogonality and nullity; differentiating horizontally and interchanging derivatives yields `q₋ ≥ s` and `q₊ ≥ n + s`.
2. **Finite-derivative universal split immersion beating the order-zero barrier (`finite_derivative_split_immersion`):** Using `Gromov.Targets.microflexibility` at `q = s + 1`, on every nonempty second-countable Hausdorff smooth `n`-manifold `M` (`n > 0`), there is a universal finite-order smooth linear differential rule taking *every* smooth symmetric 2-tensor `h` (positive, indefinite, or degenerate, with no smallness assumption) to a smooth split-signature immersion `(A, C) : M → ℝ^{s+1} × ℝ^{s+1}` with `metric A - metric C = h`, strictly beating the order-zero bound `q₊ ≥ s + n` for every `n ≥ 2`.
3. **Order-zero positive-signature sharpness (`orderZero_poly_sharp_pos`, `poly_split_metric_eq`):** An explicit global quadratic polynomial order-zero rule `(A_poly, C_poly)` into `ℝ^{n+s, n+s}` satisfies `Rule` on the open cone of positive-definite metrics (realizing *every* symmetric 2-tensor globally) and achieves exact equality `q₊ = n + s` in every dimension `n ≥ 1`.
4. **Order-zero negative-signature sharpness & exact `n = 1` tightness (`orderZero_lightCone_sharp_neg`, `orderZero_dim1_tight`):** An explicit real-analytic light-cone order-zero rule `(A_cone, C_cone)` into `ℝ^{2s, s}` on the open positive simplicial cone satisfies `Rule` and achieves exact equality `q₋ = s` in every dimension `n ≥ 1`, simultaneously achieving **both** `q₊ = 2 = n + s` and `q₋ = 1 = s` at `n = 1`.
