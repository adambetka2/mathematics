# How much freedom do the vacuum constraints leave?

[Equation and conventions](sharp-cost.md) · [Linear calculation](shrinking.md) · [Three backgrounds](cost-law.md) · [Precise nonlinear statements](../../constraints/lean/gromov/physics/weak_constraint/statement_audit.lean)

Imagine prescribing the energy and momentum errors of a single spatial slice. Which directions of the geometry remain free? For one vacuum family, we can give a local answer that survives the nonlinear terms. If we specify a sufficiently small source and choose a sufficiently small component in the kernel of the linearized constraints, they determine one nearby solution. The size of the neighbourhood shrinks as the geometry approaches a symmetry.

## What we solve

Use zero extensions of symmetric tensor fields on the Euclidean unit ball in three dimensions. Write $X=H^2_0\times H^1_0$, $Y=L^2(B;\mathbb R)\times L^2(B;\mathbb R^3)$. The Lean product norms use the maximum. Set

$$
d=r^3(|t|+r),\qquad s=\sqrt r,\qquad A_{t,r}(x)=rK_t(rx).
$$

The [vacuum family](sharp-cost.md#proposed-result-on-the-vacuum-family) has $|t|\le1$. With $\Phi$ the Hamiltonian and momentum constraints, the equation for $u=(H,P)$ in these variables is

$$
\mathcal F(u)=s^{-1}\Phi(I+sH,A_{t,r}+sP)=f .
$$

The background term vanishes [exactly](../../constraints/lean/gromov/physics/dilation/vacuum.lean). A [weak solution](../../constraints/lean/gromov/physics/weak_constraint/solutions.lean) means that compactly supported smooth symmetric perturbations converge to $su$ in $X$, their metrics are eventually positive definite on the closed ball, and their actual constraint fields converge to $sf$ in $Y$. Near zero, [every smooth approximation](../../constraints/lean/gromov/physics/weak_constraint/equation.lean) gives the same answer. The lower bound allows every solution defined by this graph closure, including ones outside the local chart.

## Cost and size of the data

There are constants $c,C,r_0>0$ independent of $t,r$. For $0<r\le r_0$ and $\|f\|\le c d^2/s$ there is a weak solution with

$$
\|u\|\le C\|f\|/d .
$$

One fixed smooth unit profile $g$, pure momentum and supported in the half ball, forces $\|u\|\ge c'\varepsilon/d$ for **every** weak solution with source $\varepsilon g$ in that range. See [weak_sharp](../../constraints/lean/gromov/physics/weak_constraint/solutions.lean). Thus the worst cost is sharp. The sufficient source size $c r^{11/2}(|t|+r)^2$ could be improved.

A [more selective test](../../constraints/lean/gromov/physics/nonlinear_cost/measured.lean) uses $p(f)=\|f\|+\|Q_{t,r}f\|_\infty$, where $Q$ reads the [ten weighted moments](../../constraints/lean/gromov/physics/cost_law/uniform.lean). Whenever $s p(f)\le c d$, the infimal cost is comparable to $p(f)$, with existence and a lower bound for all solutions. If all ten readings vanish, this allows data of order $d/s$.

## What remains free

[Prescribing curvature](observation.md) gives a geometric measurement of the remaining freedom.

Let $L=D\mathcal F(0)$ and choose a bounded linear right inverse $R$ with $\|R\|\le C/d$. Set $N(u)=\mathcal F(u)-Lu$. The [change of variables](../../constraints/lean/gromov/physics/weak_constraint/coordinates.lean)

$$
\Psi(u)=u+RN(u),\qquad P_Ru=u-RLu
$$

satisfies $L\Psi(u)=\mathcal F(u)$ and $P_R\Psi(u)=P_Ru$. Here $P_R$ is a projection onto $\ker L$ determined by the choice of $R$. On a ball of radius $\rho=c d/s$, distances under $\Psi$ change by factors between $1/2$ and $3/2$. Its image contains the ball of radius $\rho/2$. For **every** $k\in\ker L$ and $f$ with $\|k+Rf\|\le\rho/2$, there is [exactly one](../../constraints/lean/gromov/physics/weak_constraint/solutions.lean) solution inside the ball of radius $\rho$ with $P_Ru=k$. Uniqueness requires specifying that last coordinate. Kernel coordinates need not be gauge invariant.

## Why the estimate works at this regularity

The difficulty is to control the nonlinear error using only two square-integrable derivatives of $H$ and one of $P$. The second derivative of $P$ is unconstrained. Our [dilation](../../constraints/lean/gromov/physics/dilation/constraint.lean) on formal jets is

$$
D_a(g,Dg,D^2g,K,DK,D^2K)
=(g,aDg,a^2D^2g,aK,a^2DK,0).
$$

Both $\Phi$ and its linearization have weight two. We can choose $a$ separately at each point. We never differentiate the function $a(x)$.

For each nonzero smooth perturbation $v=(h,k)$ put

$$
w_v=\frac{|Dh|^2+|k|^2}{\|v\|_X^2}
+\frac{|D^2h|+|Dk|}{\|v\|_X},\qquad w_0=0.
$$

The $L^2$ norm of $w_v$ is bounded independently of $v$. The [pointwise metric estimate](../../constraints/lean/gromov/physics/sobolev/sup.lean) uses rays $x+z^4(c+y)$ leaving the support. Integrating in $y$, the fourth power of the speed contributes $z^{12}$ and cancels the Jacobian $z^{-12}$. For a pair $v,w$, take $a^{-2}=1+w_v+w_w+w_{v-w}$. All three rescaled jets are now bounded pointwise by constants times their respective norms. [Taylor's estimate on a compact set](../../constraints/lean/gromov/physics/dilation/pointwise.lean) and [integration](../../constraints/lean/gromov/physics/sobolev/readout.lean) give, locally,

$$
\|N(u)-N(v)\|_Y\le C s\max(\|u\|_X,\|v\|_X)\|u-v\|_X.
$$

Density gives the extension. The contraction $u\mapsto k+Rf-RN(u)$ gives the coordinates and the cost bounds.

## Exactly three backgrounds, even with the nonlinear terms

The [upper comparison](../../constraints/lean/gromov/physics/nonlinear_cost/measured.lean) only needs successful repairs of cost at most $M$ at $t=0,1,\sqrt r$, with $sM\le c r^4$. Then all $|t|\le1$ admit repairs of cost at most $CM$. There is also a version assuming $s\|f\|\le c r^8$ instead of the budget restriction.

[Two samples can fail by any factor](../../constraints/lean/gromov/physics/nonlinear_cost/observations.lean). The witnesses have the form $r^8 f$ for three fixed smooth profiles, with a solution at every background. Both sampling points may vary with radius. For any fixed nonzero $f$, the cost **divided by the amplitude** $r^8$ has exactly one of the uniform thresholds $0,1/2,1,3/2,2,5/2,3,4$. All occur, with the [same codimensions](../../constraints/lean/gromov/physics/nonlinear_cost/spectrum.lean) as in the linear calculation. A fixed source of constant amplitude need not stay in this regime.

## Scope and reproduction

The formal equations live on the rescaled unit ball. The separate [change of physical units](sharp-cost.md#1-put-the-problem-on-the-unit-ball) is explained in prose. No smooth regularity upgrade, spacetime evolution or observational prediction follows. The argument establishes a sufficient neighbourhood, with no claim of optimal source radius or historical priority.

With the [local dependencies](shrinking.md#reproduce-locally) present, use

```sh
./verify.sh dilation
./verify.sh sobolev
./verify.sh weakconstraint
./verify.sh nonlinearcost
```
