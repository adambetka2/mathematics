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

[Proof](lean/mixed_decomposition/proof.lean) and [audit](lean/mixed_decomposition/audit.lean) give both shortlist obstructions.

- A sufficiently large rectangular jet image with nonempty interior
  requires (2a+b ≥ s), both for unrestricted formal jets and for
  actual smooth maps on an arbitrary open chart.
- A finite-order smooth linear differential right inverse of the
  linearized decomposition requires (2a+b > s). The theorem
  `first_variation` differentiates the actual metric along the affine
  family of variations. The proof uses the project's Spencer
  `extra_copy_order` with a single potential translated by a constant.
  Weight columns need not vanish on constants.
- `strict_assignment` also allows groups of potentials sharing one
  scalar weight. This gives the strict inversion obstruction for
  arbitrary assignments of free scalar weights.

These results leave the existence and sufficiency questions at equality
and above the threshold unresolved.
