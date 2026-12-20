# 10. G24, formal realizations

Source — [G24, formal realizations](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=34)

## Target from the shortlist

**Direct special case.** For the odd diagonal target, continuous tensors admit continuous fibrewise solutions with $S_p+n$ entries by the spanning frame in D and signed roots. These formal maps need not be injective.

## Statement check

[Gromov, p. 34, question 24](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=34)
asks when a continuous family of tangent maps over a given map pulls back
the prescribed tensor. For the constant odd diagonal tensor on Euclidean
space, the base map is arbitrary. Rows of a linear map are covectors, and
its pullback is the sum of their powers. There is no injectivity requirement.
The repository and public Lean search found the project's pointwise power
basis but no matching global section result.

Use the same chart identifications as #11. Compatible means the covectors
glue and the tensor equation for scalar coefficients is independent of chart.
The spanning hypothesis is pointwise surjectivity alone, with no supplied
continuous splitting. The separate trivialized statement assumes neither
spanning nor a preselected frame and uses exactly S_p rows.

## First step

[Proof](lean/formal_realizations/proof.lean) and [audit](lean/formal_realizations/audit.lean). The trivialized result holds
for arbitrary topological bases, continuous prescribed tensors and odd p.
For varying spanning covectors the coefficient vector is
$A^T(AA^T)^{-1}\sigma$, with A the matrix of powers. This is continuous
and orthogonal to the homogeneous kernel. Thus two charts with the same
affine solution set give the same coefficient vector. Taking signed odd
roots now preserves continuity and chart compatibility.

## Manifold statement

[ContinuousTensor](lean/formal_realizations/manifold.lean) uses local smooth coordinates with
continuous scalar coefficients. This allows all continuous symmetric
tensors, since products of differentials of coordinate functions span
each fibre in a coordinate chart. Conversely each such local sum is
continuous. [ManifoldBound](lean/formal_realizations/manifold.lean) asks for global covectors
of the form cᵢ dzᵢ with continuous cᵢ and smooth zᵢ. These define continuous
fibrewise linear maps, and the potentials can be fixed independently
of the tensor. No derivative of the continuous coefficients is used.

## Result

[Global theorem](lean/formal_realizations/global.lean) and [expanded audit](lean/formal_realizations/global_audit.lean)
verify the bound for all odd degrees on positive-dimensional, Hausdorff,
second-countable smooth manifolds without boundary. The
[spanning theorem](../gromov-13-differential-waring/lean/differential_waring/frame.lean) supplies the
potentials simultaneously at all points. The [selection proof](lean/formal_realizations/selection.lean)
first solves for smooth monomials, then takes local linear combinations
with the continuous coefficients. Continuous partitions of unity preserve
the affine equations. Signed odd roots absorb the resulting weights.
