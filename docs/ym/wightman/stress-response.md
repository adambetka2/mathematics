# The stress response to a change on one time slice

[Research plan](stress-block.md) · [Divergence calculation](stress-divergence.md) · [Time reflection](stress-innovation.md) · [Physical target](../status.md)

**Paper calculation.** One can optimize a family of odd probes on a finite Wilson torus explicitly. Only a derivative of a one-unit transfer kernel, its conditional covariance and one mixed moment enter. The lower bound (4) on the actual running-coupling theory is open.

## 1. A response and its cost

Fix a box and coupling on the realizing refinement. Use link coordinates for time, with $h=D_N$ links per physical unit and $2T$ the period. Write $X=X_0$, $U=X_T$, $X_\pm=X_{\pm h}$ for spatial link arrays. Work with the ordinary periodic measure and the prescribed [complex stress difference](../status.md#exactly-what-to-prove-at-finite-cutoff) $A_n$. Its entire stencil must lie strictly inside $(h,T)$. Set $F_n=\mathbb E[A_n\mid X,U]$, $B_n=\|F_n\|^2$. The pin at $U$ is essential for the norm identity.

Let $K_h(x,z)$ be the positive density for a slab of $h$ time steps, with fixed spatial links $x,z$ at the ends. Integrate every other link in the slab against probability Haar and assign each end half its spatial action. The kernel is symmetric by time reflection. The gradient below is in the first endpoint using the product link metric. Define the real random tangent vector at $X$
$$
 S=\nabla_1\log K_h(X,X_+) - \nabla_1\log K_h(X,X_-).
$$
A common scalar normalization or multiplication of the kernel by $a(x)a(z)$ with smooth positive $a$ cancels. Differentiation at fixed mesh is legitimate by smoothness and compactness. Time reflection sends $S$ to $-S$. Endpoint gauge rotations transport the gradient isometrically. In particular purely gauge tangents at $X$ pair to zero.

With column vectors in a real orthonormal frame set
$$
 H_n(X)=\mathbb E[S A_n\mid X],\qquad M(X)=\mathbb E[SS^\top\mid X].
$$
Write $G_+=\nabla_1\log K_h(X,X_+)$. Then
$$
 \boxed{H_n=\mathbb E[\nabla_X F_n\mid X],\qquad
 M=2\,\mathbb E[\operatorname{Cov}(G_+\mid X,U)\mid X].}       \tag{1}
$$
Indeed, condition on both pins. In the positive half the conditional density of $X_+=z$ is proportional to $K_h(X,z)K_{T-h}(z,U)$. The conditional expectation of the mark given $X_+,U$ has no remaining $X$ dependence. Differentiating the normalized integral for $F_n$ gives $\mathbb E[G_+ A_n\mid X,U]-F_n\mathbb E[G_+\mid X,U]$. The negative half supplies the subtracted term by conditional independence and reflection. The two scores before subtraction are conditionally independent and identically distributed, giving the second assertion. The outer conditional expectation in (1) is taken **after** differentiation. Differentiating the law of $U$ given $X$ would add another term.

## 2. Optimize before taking limits

For a measurable complex field $v(X)$ put $W_v=v(X)^\top S$, with finite second moment. Each such probe is odd about time zero and supported in $[-h,h]$. Using $^*$ for adjoint and $\dagger$ for the Moore–Penrose inverse,
$$
 \mathbb E[\bar W_v A_n]=\mathbb E[v^* H_n],\qquad
 \|W_v\|^2=\mathbb E[v^* M v],\qquad
 \boxed{\sup_v\frac{2|\mathbb E[\bar W_v A_n]|^2}{\|W_v\|^2}
       =2\,\mathbb E[H_n^*M^\dagger H_n].}                     \tag{2}
$$
Use zero for null probes. Indeed $H_nH_n^*\preceq \mathbb E[|A_n|^2\mid X] M$ by conditional Cauchy. Thus $H_n$ lies in the range of $M$ and $H_n^*M^\dagger H_n\le\mathbb E[|A_n|^2\mid X]$. Cauchy in the $M$ norm gives (2) with equality at $v=M^\dagger H_n$, a measurable choice. Only $W_v$ has to be in $L^2$. One can equivalently truncate $v$ and pass to the supremum. The crude bare variance bound establishes integrability at a single cutoff and is never passed to the limit. Gauge covariance makes the optimizer equivariant for a gauge-invariant mark.

Translate the probe back one unit. The lattice rounding preserves $A_n=\tau_h A_{n-2}$ exactly. The [time-odd inequality](stress-innovation.md#1-one-trial-in-a-fixed-slab), applied to this family of optimizers, yields for fixed $n\ge2$
$$
 \limsup_j\limsup_N 2\,\mathbb E[H_n^*M^\dagger H_n]\le D_{n-2}-D_n,       \tag{3}
$$
where $D_n$ is the unselected limit of $B_n$ in the same normalization. In particular the following is sufficient on that refinement
$$
 \boxed{\exists\eta>0\quad\exists^\infty n\quad\exists^\infty j
 \quad\exists^\infty N,\qquad
             2\,\mathbb E[H_n^*M^\dagger H_n]\ \ge\ \eta B_n>0.}         \tag{4}
$$
Each index is arbitrarily large with all earlier indices fixed. At each successful time $D_{n-2}\ge(1+\eta)D_n$. One of the two consecutive step ratios is at least $\sqrt{1+\eta}$. Hence the [stress theorem](../../../ym/lean/wightman/shift_stress.lean#L102) gives a selected sharp edge
$$
                          m\ge\tfrac14\log(1+\eta).
$$
This avoids a uniform inverse estimate on $M$, any spatial localization requirement, and any limit of derivative fields. The optimal value here is over scores linear in $S$ with coefficients depending on $X$. The [entire odd subspace](stress-innovation.md#2-which-trial-to-estimate) can be larger.

## 3. Where GTG could help

For spatially localized probes, [summing over a disjoint packing](stress-packing.md) avoids estimating the cross-patch Gram matrix at the cost of using the full divergence variance. The test here permits overlapping and spatially extended probes.

One can work with an arbitrary finite list $v_i(X)$, for example [gradients of flowed commutator loops](stress-divergence.md#4-a-gauge-invariant-candidate) at several radii, their translated differences, and ordinary spatial action gradients as controls. Use the actual signed response, which may be small even when each commutator has a large mean. Form
$$
 r_i=\mathbb E[v_i^* H_n],\qquad G_{ik}=\mathbb E[v_i^*M v_k].
$$
The best value in the complex span is $2r^*G^\dagger r$. The matrices transform by congruence under changes of basis. A very small eigenvalue by itself says little about the quotient. A nested enlarged list can only improve it.

There is a way to **avoid computing the transfer kernel**. Let $S_0=\nabla_X V_- - \nabla_X V_+$ use the two original Wilson half actions, including the coupling. Only plaquettes touching $X$ contribute. Conditional on $X,X_+,X_-$ and the remaining exterior, integrating the two open unit slabs sends $S_0$ to $S$ by differentiation under the integral. The exterior includes the mark. Thus
$$
 r_i=\mathbb E[v_i^* S_0 A_n],\qquad
 G\preceq G^{(0)},\qquad G^{(0)}_{ik}=\mathbb E[(v_i^*S_0)(S_0^\top v_k)].
$$
Any partial integration inside the slabs preserves the response and reduces the cost in positive semidefinite order. Integrate reflected sets on the two sides. This gives a hierarchy of sufficient tests using progressively larger conditional integrations. If a probe has zero cost at some level, its response vanishes. The comparison of optimal values follows by testing each coefficient vector, even in the singular case.

Here is a specific pair of estimates to try. Normalize each nonzero trial to unit ordinary variance after a chosen amount of integration. Write $\widetilde G,\widetilde r$ in this normalization and discard zero trials. It suffices that, uniformly on the successful boxes,
$$
 \|\widetilde G\|_{\rm op}\le C,\qquad
 \sum_i|\widetilde r_i|^2\ge c B_n,\qquad c>0,\quad C<\infty .           \tag{5}
$$
Indeed (5) gives (4) with $\eta=2c/C$ by spectral decomposition on the range. An upper bound by block row sums of norms would suffice for the first estimate. For local directions one can first change basis inside each patch using its measured covariance. The second estimate is a lower bound for the part of the predicted stress carried by these directions. The profile of the responses and the cost of summing them can now be studied separately. Nothing requires any one patch to see a fixed fraction. A translation-invariant scalar probe loses the spatial difference, so retain the individual translates until the final optimization.

A useful falsification is to compare raw and partially integrated probes at matched physical radii, adding the commutator directions **after** the ordinary action directions. If $G_{11}$ denotes the Gram matrix of the control span, the gain from one unit-variance new probe of cross column $b$ and response $s$ is
$$
 \frac{2|s-b^*G_{11}^\dagger r_1|^2}{1-b^*G_{11}^\dagger b}.
$$
Use zero if the residual probe vanishes. This follows by orthogonally projecting off the control span. The gain isolates the genuinely additional signed information carried by the non-Abelian direction. Numerical gain is a test of the choice of directions. A proof still needs the physically uniform estimates, with the construction's actual stress token.
