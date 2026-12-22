# Differential Waring decompositions on manifolds

[Gromov, question 13](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=9) asks for the minimum number of $p$-th powers of exact one-forms needed to write a symmetric tensor of degree $p$.

**Theorem.** Let $M$ be a smooth, Hausdorff, second-countable manifold without boundary of dimension $n\ge1$, let $p\ge3$ be odd and let $S_p=\binom{n+p-1}{p}$. Let $g$ be a smooth homogeneous form of degree $p$ on the tangent bundle, that is, locally a finite sum $\sum_j a_j\prod_{k=1}^p dz_{jk}$ with smooth $a_j$, $z_{jk}$. Then there are smooth functions $f_1,\dots,f_N$ on $M$ with
```math
g=\sum_{i=1}^N (df_i)^p,\qquad N=\begin{cases}(p+2)(S_p+n)&\text{if }M\text{ is compact},\\ 2p\,(S_p+n)&\text{in general.}\end{cases}
```
These are upper bounds; the minimum remains open.

## Proof

Set $m=S_p+n$.

**Step 1. Exact covectors whose powers span.** For every $p$, odd or even, there are smooth functions $z_1,\dots,z_m$ on $M$ such that at every point the powers $(dz_j)^p$ span all forms of degree $p$ on the tangent space. (`spanning`)

In a chart let $u_j(x)$ be the gradients and perturb each by a constant vector $A_j$. If spanning fails at $x$, a nonzero form $P_b(v)=\sum_s b_s\prod_k v_{s_k}$ vanishes at every $u_j(x)+A_j$; normalize one coefficient $b_s=1$. At a zero of $P_b$, a direction from a fixed countable dense set reaches a point where $P_b\ne0$, and analyticity on that line gives a finite order of vanishing. A derivative of one lower order then vanishes with nonzero directional derivative. (`hit`) This gives $m$ equations with independent differentials in the $m$ perturbation blocks, plus the normalization. (`covered`) The variables $(A,x,b)$ have dimension $mn+n+S_p$, so each regular zero set projects to a set of dimension at most $mn-1$ in $A$. With countably many choices of directions, orders and normalizations, the good perturbations are dense. (`perturb`)

On the manifold, take a locally finite smooth bump covering and add to the coordinates of each chart a linear perturbation multiplied by its bump. (`z`, `z_ok`) Where one bump equals one, changing its parameter shifts the gradients by an arbitrary constant. (`move`) On each of countably many compact sets of this kind, spanning is open and dense in the parameters. (`open_good`, `dense_good`) Baire's theorem gives one choice that works everywhere.

**Step 2. Smooth coefficients.** Because the powers span at every point, there are smooth functions $c_1,\dots,c_m$ with
```math
g=\sum_{j=1}^m c_j\,(dz_j)^p .
```
Locally the coefficients are $B^T(BB^T)^{-1}$ applied to $g$, where the columns of $B$ are the powers of the gradients; they are glued with a partition of unity. (`smooth_coeff`, `local_atom`, `glue_local`, `glue_coeff`, `coefficients`)

**Step 3. One weighted power on a general manifold.** There is a smooth map $H\colon\mathbb R^2\to\mathbb R^{2p}$ with
```math
\sum_{i=1}^{2p}(dH_i)^p=y\,(dx)^p
```
on the whole plane, from the affine line formula of the [higher order PDE results](../gromov-higher-order-pde/). (`global_plane`) Pulling back along $(z_j,c_j)\colon M\to\mathbb R^2$ writes $c_j(dz_j)^p$ as $2p$ exact powers. (`transfer`, `general_cost`)

**Step 4. One weighted power on a compact manifold.** There is $H\colon\mathbb R^2\to\mathbb R^{p+2}$, smooth on the strip $|y|<1$, with $`\sum_i(dH_i)^p=y\,(dx)^p`$ there. (`strip_full`) On compact $M$ choose $C>\sup|c_j|$, apply the strip formula to $(z_j,c_j/C)$ and multiply every output by $C^{1/p}$, which is allowed since $p$ is odd. This writes $c_j(dz_j)^p$ as $p+2$ exact powers. (`compact_cost`)

**Step 5. Conclusion.** Apply Step 3 or Step 4 to each of the $m$ terms of Step 2 and add. $\qquad\blacksquare$ (`assemble`, `compact`, `general`)

**Remark.** For $p=3$ a global five-term formula improves the general bound to $5(S_3+n)$; see [exact cubes](../gromov-28-exact-cubes/).

## Lean

| File | Content |
|---|---|
| [Statement.lean](lean/DifferentialWaring/Statement.lean) | Spanning families, decompositions and the compact bound |
| [Regular.lean](lean/DifferentialWaring/Regular.lean) | Regular equations for a failure of spanning |
| [Strata.lean](lean/DifferentialWaring/Strata.lean) | Finite order of vanishing along a line |
| [Avoid.lean](lean/DifferentialWaring/Avoid.lean) | Dense good perturbations in a chart |
| [Bump.lean](lean/DifferentialWaring/Bump.lean) | Bump-weighted perturbations of chart coordinates |
| [Motion.lean](lean/DifferentialWaring/Motion.lean) | Changing one bump parameter |
| [Continuity.lean](lean/DifferentialWaring/Continuity.lean) | Continuity of chart gradients |
| [Baire.lean](lean/DifferentialWaring/Baire.lean) | Spanning is open and dense on compact sets |
| [Frame.lean](lean/DifferentialWaring/Frame.lean) | Spanning family on the manifold |
| [Chart.lean](lean/DifferentialWaring/Chart.lean) | Differentials in charts |
| [Solver.lean](lean/DifferentialWaring/Solver.lean) | Smooth solution of the linear system |
| [Atom.lean](lean/DifferentialWaring/Atom.lean) | Local coefficients for one product |
| [GlueLocal.lean](lean/DifferentialWaring/GlueLocal.lean) | Local coefficients for a tensor |
| [Glue.lean](lean/DifferentialWaring/Glue.lean) | Global coefficients by partition of unity |
| [Coefficients.lean](lean/DifferentialWaring/Coefficients.lean) | Global coefficient theorem |
| [Plane.lean](lean/DifferentialWaring/Plane.lean) | Weighted power on the plane with $2p$ terms |
| [Strip.lean](lean/DifferentialWaring/Strip.lean) | Weighted power on a strip with $p+2$ terms |
| [Cost.lean](lean/DifferentialWaring/Cost.lean) | One weighted power on a manifold |
| [Assembly.lean](lean/DifferentialWaring/Assembly.lean) | Adding the terms |
| [Proof.lean](lean/DifferentialWaring/Proof.lean) | Compact and general bounds |
| [Audit.lean](lean/DifferentialWaring/Audit.lean) | The statements in full, with axiom reports |
