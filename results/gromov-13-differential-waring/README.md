# 7. G13, differential Waring

Source — [G13, differential Waring](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=9)

## Target from the shortlist

**Near, global bound.** For odd $p$ on compact smooth sources target $(p+2)(S_p+n)$ functions. The unrestricted minimum remains open in this screen. See [proof note D](../../docs/plan/targets.md).

## Statement check

[Gromov question 13](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=9)
asks for the minimum number of powers in a differential Waring decomposition.
This target concerns an upper bound for smooth odd-degree tensors.
A public Lean search, including the OpenAI catalogue, found the project's
Euclidean formulas and no matching global manifold bound.

As in [#24](../gromov-54-odd-degree-globalization/lean/globalization/statement.lean), a tensor is given locally by
smooth coefficients and products of differentials. We use smooth manifolds
without boundary in ordinary Euclidean coordinates, with positive
dimension n. Exactness is global, with a single smooth potential for
each summand. No immersion or embedding is required.

## Bounds

Write $S_p=\binom{n+p-1}{p}$. For odd $p\ge3$ the
[proof](lean/differential_waring/proof.lean) gives $(p+2)(S_p+n)$ smooth potentials on compact
manifolds and $2p(S_p+n)$ on general second-countable smooth manifolds.
The [audit](lean/differential_waring/audit.lean) spells out both cardinalities and the identity
on every tangent vector. These are upper bounds. The minimum remains open.

## A spanning family of exact covectors

[The spanning theorem](lean/differential_waring/frame.lean) works in every degree, regardless
of parity. Set $m=S_p+n$. In a chart let $u_j(x)$ be the current
coordinate gradients. Perturb each by a constant vector $A_j$. Failure
of spanning gives a nonzero homogeneous polynomial
$P_b(v)=\sum_s b_s\prod_{k=1}^p v_{s_k}$ with
$P_b(u_j(x)+A_j)=0$ for every $j$. Normalize one coefficient $b_s=1$.

At any zero of $P_b$, choose a direction from a fixed countable dense
set whose line reaches a point with nonzero value. Analyticity on that
line gives a finite order of vanishing. Its derivative of one lower
order vanishes there with nonzero directional derivative. The
[strata](lean/differential_waring/strata.lean) and [regularity proof](lean/differential_waring/regular.lean) use this
operation independently for each $j$. The $m$ resulting equations have
independent differentials in the $m$ perturbation blocks. The
normalization supplies one more independent equation.

The variables $(A,x,b)$ have dimension $mn+n+S_p$. Each regular
zero set has dimension at most $mn-1$. There are only countably many
choices of directions, orders and normalizing indices. The
[Hausdorff dimension argument](lean/differential_waring/avoid.lean) therefore leaves a dense
set of perturbations which work everywhere in the chart.

On the manifold, take a locally finite smooth bump covering. For each
bump add the corresponding linear perturbation of its chart coordinates
multiplied by that bump. The family has countably many parameters, and
the sum is locally finite. On the interior where one bump equals one,
changing its parameter shifts the gradient by an arbitrary constant
matrix. Cover the manifold by countably many compact neighborhoods of
this kind. On each, spanning is [open and dense](lean/differential_waring/baire.lean) in the
parameter space. Baire's theorem gives a single choice working on every
neighborhood.

## Removing the coefficients

The [coefficient theorem](lean/differential_waring/coefficients.lean) solves locally with
$B^T(BB^T)^{-1}$, where the columns of $B$ are the powers of the
chosen gradients. [Polarization and gluing](lean/differential_waring/glue.lean) give global
smooth coefficients $a_j$ with $g=\sum_j a_j(dz_j)^p$.
[One-term conversion](lean/differential_waring/cost.lean) applies the unrestricted affine
plane formula to $(z_j,a_j)$ on a general source. On compact sources,
divide the coefficient by a positive constant larger than its
absolute value, use the strip formula and rescale every output by
the positive $p$-th root of that constant.

## Verification

```sh
lake build +differential_waring.proof
lake env lean --root=results/gromov-13-differential-waring/lean -DwarningAsError=true results/gromov-13-differential-waring/lean/differential_waring/audit.lean
```

Both passed. The spanning theorem and both bounds depend only on
`propext`, `Classical.choice`, and `Quot.sound`.
