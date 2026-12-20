# Three backgrounds determine the worst cost

[Precise system and units](shrinking.md) · [Ten test fields](vacuum-modes.md) · [Lean statements](../../constraints/lean/gromov/physics/cost_law/statement_audit.lean) · [All exponents](../../constraints/lean/gromov/physics/exponents/statement_audit.lean)

Suppose we know the effort needed to correct a given constraint error at the centre of a family of spatial geometries and at a regular member. Could an intermediate geometry cost arbitrarily more than both? **Yes.** For a smooth compact density dipole $(\partial_y+2\partial_z)\phi$ of unit-integral seed and zero momentum, each fixed background allows cost $O_t(r^{-2})$. Along $t=\sqrt r$, every solution costs at least $c r^{-5/2}$ and a solution at this order exists. [The proof](../../constraints/lean/gromov/physics/cost_law/dipole.lean) allows arbitrary higher moments of the seed.

## Exactly three samples

Let $m(t,r,f)$ be the infimum of $\|x\|_{H^2_0\times H^1_0}$ over solutions of $L_{t,r}x=f$ for the [weak constraint derivative](../../constraints/lean/gromov/physics/shrinking/weak.lean) at $(I,rK_t(r\,\cdot))$ on the unit ball. For some $C,\delta>0$, for all $0<r\le\delta$ and every $L^2$ source $f$,

$$
\sup_{|t|\le1}m(t,r,f)
\le C \max_{u\in\{0,1,\sqrt r\}}m(u,r,f).
$$

The reverse inequality holds with constant one. The formal [upper theorem](../../constraints/lean/gromov/physics/cost_law/three.lean) gives one bounded linear solver per $(t,r)$ achieving the bound whenever all three tests admit solutions below the same budget. No minimizer is assumed. The source may change with radius, and must be the same across the three tests at each radius.

The [lower theorem](../../constraints/lean/gromov/physics/cost_law/minimum.lean) fixes three smooth compact sources once and for all. For every $K>0$, every sufficiently small radius, and **every pair** $u,v\in[-1,1]$, one of the three sources admits solutions below some budget $M>0$ at both $u$ and $v$, yet every solution for some other background costs more than $KM$. This allows the pair of backgrounds to depend on radius. It tests a common choice for all sources.

### Why the square root appears

Write $s=\sqrt r$. The [two-sided estimate](../../constraints/lean/gromov/physics/cost_law/uniform.lean) compares cost with $\|f\|+\|Qf\|_\infty$. Each of the ten components of $Qf$ has denominator $s^8(|t|^p+s^2)$ with $p=0,1,2$ and numerator a polynomial in $s,t$. Of its 82 coefficients, the 47 [bounded terms](../../constraints/lean/gromov/physics/cost_law/leading.lean) contribute at most $C\|f\|$ after division. Every remaining term is affine in $t$. For fixed $s$ its sum $P$ satisfies

$$
aP(t)=(a-t)P(0)+tP(a).
$$

Use $a=1$ for $p=0,1$ and $a=s$ for $p=2$. The [weighted interpolation inequality](../../constraints/lean/gromov/physics/cost_law/interpolate.lean) costs at most a factor three. For $p=2$ the crossover is exactly where $t^2=s^2$. No hypothesis about the source's higher moments enters this reduction.

### Why two fail

Choose sources whose moments through degree four all vanish except the ones specified below. [Moment surjectivity](../../constraints/lean/gromov/physics/moments/prescribe.lean) gives compact smooth representatives. The [exact formulas](../../constraints/lean/gromov/physics/cost_law/signals.lean) show which regimes these sources detect.

| Prescribed nonzero moments | Factor multiplying $Qf$ | Absolute value of the distinguishing component |
|---|---:|---:|
| $\int J_y=1$ | $s^8$ | $s^2/(\lvert t\rvert+s^2)$ |
| $\int y\rho=-3,\ \int z\rho=-6$ | $s^5$ | $s\lvert t\rvert/(t^2+s^2)$ |
| $\int xzJ_x=-1$ | $s^2$ | $\lvert t\rvert/(1+s^2)$ |

The other components are zero except two in the middle row bounded by $2s$. Each distinguished component is at least $1/2$ at its own test. At one common $t$, each pairwise product is at most $s$. Thus two observations must leave at least one of the three responses small. The [separation proof](../../constraints/lean/gromov/physics/cost_law/separate.lean) makes this quantitative before passing to the actual solution norm.

## The price of uniformity

For a fixed source and $m=0,1,2,3$ the [pointwise theorem](../../constraints/lean/gromov/physics/fixed/pointwise.lean) makes these three conditions equivalent.

* Both $t=0$ and $t=1$ admit cost $O(r^{-m})$.
* Every fixed $|t|\le1$ admits cost $O_t(r^{-m})$, with constants and cutoff radius allowed to vary.
* The full interval admits cost $O(r^{-m-1/2})$ with common constants and cutoff radius.

The argument groups the rows by radius degree and reads off the coefficients of a one-variable polynomial. A fixed parameter sees only integer powers. The values at 0 and 1 recover the affine part of each row. When the denominator involves $t^2+r$, a surviving linear term in $t$ can cost an extra half-power. This loss is attained at **each** of $m=0,1,2$ by a compact smooth source. At $m=3$ the uniform bound improves to $O(r^{-3})$. The [fixed ranks and quantifiers](../../constraints/lean/gromov/physics/fixed/statement_audit.lean) separate these claims from the three-sample theorem, where the source may vary with radius.

## Every real cost exponent

For a fixed nonzero source the sharp uniform exponent is always one of

$$
0,\quad \tfrac12,\quad 1,\quad \tfrac32,\quad 2,\quad \tfrac52,\quad 3,\quad 4.
$$

[Each occurs on a compact smooth source](../../constraints/lean/gromov/physics/exponents/realize.lean). If the least exponent is $a$, solutions cost at most $C_f r^{-a}$ uniformly. Along a **single** one of $0,1,\sqrt r$, every solution costs at least $c_f r^{-a}$ for all sufficiently small $r$. The reason is that on these three paths each weighted numerator becomes an ordinary polynomial in $s$. [Factoring at zero](../../constraints/lean/gromov/physics/exponents/paths.lean) leaves either a lower bound at the current power or room for one full power of $s$ of improvement.

For arbitrary real $b\ge0$, the linear subspace of sources admitting cost $O(r^{-b})$ has [codimension](../../constraints/lean/gromov/physics/exponents/classify.lean)

| $b$ | $[0,1/2)$ | $[1/2,1)$ | $[1,3/2)$ | $[3/2,2)$ | $[2,5/2)$ | $[5/2,3)$ | $[3,4)$ | $[4,\infty)$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Codimension | 26 | 24 | 16 | 15 | 10 | 8 | 2 | 0 |

For $b<0$ only the zero source qualifies. There is no $7/2$ threshold in this uniform fixed-source spectrum. The [worst cost at a prescribed moving background](shrinking.md) can have exponent $7/2$ on the square-root path. The two questions use different quantifiers.

Everything here uses the rescaled linearized constraint system on one three-dimensional family. A [nonlinear extension](nonlinear.md#exactly-three-backgrounds-even-with-the-nonlinear-terms) proves the comparison and its sharpness for sufficiently small sources. The inferred price concerns the norm of changes of initial data. No conclusion about spacetime evolution, particles or observations follows from the count. The [replay commands](vacuum-modes.md#what-the-formal-table-covers) use the local versions of [the two dependencies](shrinking.md#reproduce-locally).
