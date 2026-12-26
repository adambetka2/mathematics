# Exact cubes on smooth manifolds

[Gromov, question 28](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=35) asks how many cubes of exact one-forms are needed to write a symmetric cubic tensor.

**Theorem.** Let $M$ be a smooth, Hausdorff, second-countable manifold of dimension $n\ge1$ and let $S_3=\binom{n+2}{3}$ be the dimension of the space of cubic forms in $n$ variables. Every smooth symmetric cubic tensor $g$ on $M$ is a sum of $5(S_3+n)$ cubes of exact one-forms:
```math
g=\sum_{i=1}^{5(S_3+n)} (df_i)^3 .
```
The minimum number and the low-regularity question remain open.

## Proof

**Step 1. Functions whose cubes span.** There are $N=S_3+n$ smooth functions $z_1,\dots,z_N$ on $M$ such that at every point the cubes $(dz_j)^3$ span all cubic forms on the tangent space. (`spanning`)

**Step 2. Smooth coefficients.** Because the cubes span at every point, there are smooth functions $c_1,\dots,c_N$ on $M$ with
```math
g=\sum_{j=1}^N c_j\,(dz_j)^3 .
```
They are found locally and glued with a partition of unity. (`coefficients`)

**Step 3. One weighted cube is five exact cubes.** There is a smooth map $H=(H_1,\dots,H_5)\colon\mathbb R^2\to\mathbb R^5$ with
```math
\sum_{i=1}^5 (dH_i)^3 = y\,(dx)^3
```
on the whole plane. This is the case $p=3$ of the [minimum power width](../../solved/gromov-44-minimum-power-width/). (`Wave3.Width.five`)

Given smooth functions $z$ and $c$ on $M$, pull this identity back along $(z,c)\colon M\to\mathbb R^2$. The functions $H_i(z,c)$ are smooth on $M$ and
```math
\sum_{i=1}^5 \big(d\,H_i(z,c)\big)^3 = c\,(dz)^3 .
```
Compactness is not used, since $H$ is defined on the whole plane. (`general_cost_cubic_five`)

**Step 4. Conclusion.** Apply Step 3 to each of the $N$ terms in Step 2. This writes $g$ as a sum of $5N=5(S_3+n)$ exact cubes. $\qquad\blacksquare$ (`cubes_general_five`)

**Remark.** Without the global map $H$, the argument for odd powers $p$ through [differential Waring on manifolds](../gromov-13-differential-waring/) gives $(p+2)(S_p+n)$ for compact $M$ and $2p(S_p+n)$ in general. For $p=3$ these are $5(S_3+n)$ and $6(S_3+n)$. (`cubes_compact`, `cubes_general`)

## Lean

| File | Content |
|---|---|
| [Statement.lean](lean/ExactCubes/Statement.lean) | Definition of the bound |
| [UpperBounds.lean](lean/ExactCubes/UpperBounds.lean) | $5(S_3+n)$ for compact $M$, $6(S_3+n)$ in general |
| [NoncompactBound.lean](lean/ExactCubes/NoncompactBound.lean) | $5(S_3+n)$ in general |
| [Audit.lean](lean/ExactCubes/Audit.lean) | The statements in full, with axiom reports |
