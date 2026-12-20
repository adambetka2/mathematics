# Can we reconstruct the curvature from finitely many readings?

[Nonlinear equation](nonlinear.md) · [Precise statements](../../constraints/lean/gromov/physics/observation/statement_audit.lean) · [How this fits the project](../plan/program.md)

On one family of vacuum initial data the answer is **no**, even with exact readings and an arbitrary decoding rule. We allow a measuring device to depend continuously on both the initial data and the curvature. Our conclusion concerns a specific component in fixed coordinates.

## A pair that gives identical readings

On the Euclidean unit ball $B$ use $X=H^2_0\times H^1_0$ for the pair of tensor perturbations $x=(h,k)$. We perturb $(I,rK_t(r\,\cdot))$ by $x$ and impose the [weak vacuum constraints](../../constraints/lean/gromov/physics/weak_constraint/solutions.lean) at unit amplitude. Write $C(x)=R^0{}_{101}(I+h)$ for the spatial curvature component. Its [definition](../../constraints/lean/gromov/physics/curvature/geometry.lean) agrees in $L^2(B)$ with the limit along every smooth compact approximation in $X$ on these solutions.

There are constants $K,c,\eta>0$. Fix $\lvert t\rvert\le1$, $0<r\le\eta$ and $0<\rho\le c r^3(\lvert t\rvert+r)$. For every finite $m$ and every continuous map $g:X\times L^2(B)\to\mathbb R^m$ we can find two weak vacuum solutions $x,y$ of norm at most $K\rho$ with

$$
g(x,C(x))=g(y,C(y)),\qquad \lVert C(x)-C(y)\rVert_2\ge 2\rho.
$$

The [pair depends on the device](../../constraints/lean/gromov/physics/observation/vacuum.lean#L24). We make no assertion that one pair fools every possible measurement.

## The proof in three steps

1. We construct [linear modes](../../constraints/lean/gromov/physics/modes/linear.lean) by concentrating a [compact seed](../../constraints/lean/gromov/physics/modes/seed.lean). A bounded correction keeps the linearized constraints zero while leaving infinitely many independent curvature directions.
2. We [solve the nonlinear equations](../../constraints/lean/gromov/physics/prescribe/statement_audit.lean) on a ball in an infinite-dimensional closed subspace $U\subset L^2(B)$. For each $w$ in that ball we get initial data $x(w)$ depending continuously on $w$, with $P_U C(x(w))=w$ exactly. We can choose $U$ in the kernel of any given finite collection of continuous linear curvature readings. This last assertion concerns the projected component.
3. Restrict $w$ to a radius-$\rho$ sphere in $m+1$ directions. [Borsuk–Ulam](../../constraints/lean/gromov/physics/antipodal/borsuk_ulam.lean) gives an antipodal pair with equal readings. Their projected curvatures differ by $2\rho$, so their full curvature components differ by at least that much.

Even a discontinuous decoder must make an error of at least $\rho$ on one of the two projections. Returning the centre of the ball always achieves that bound. The [exact minimax error](../../constraints/lean/gromov/physics/observation/minimax.lean#L35) for the projected variable is therefore $\rho$.

The proof concerns weak data on a spatial slice. Distinguishing diffeomorphism classes, passing to spacetime evolution and identifying gauge-invariant quantum observables all require additional arguments.

Run `./verify.sh prescribe`, `./verify.sh antipodal` and `./verify.sh observation` from the math directory.
