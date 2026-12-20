# The metric-inducing operator with a curved target

[Nonlinear lifting](../../../results/gromov-42-smooth-targets/README.md) · [Exact target](../../../results/gromov-42-curved-targets/lean/gromov/curved/statement.lean) · [Audited roots](../../../results/gromov-42-curved-targets/lean/gromov/curved/audit.lean) · [Necessary conditions for a failure](coisotropic.md) · [Gromov, item 42, pp. 41–42](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=42)

**We proved 42 for a substantial class of curved metrics in every dimension covered by the conjecture.** Write $s_n=n(n+1)/2$. For every $n\ge1$ and $q>s_n$, our [theorem](../../../methods/lean/gromov/unification/background.lean#L38) gives a single finite-order differential right inverse of the linearized metric operator on a Whitney-open dense family of maps, for targets satisfying our [chart criterion](background.md). We allow any metric signature.

On $\mathbb R^q$, [one sufficient condition](../../../results/gromov-42-curved-targets/lean/gromov/curved/background/metric.lean#L48) is that the metric coefficients belong to a finitely generated real algebra of smooth functions closed under coordinate differentiation. For instance, $\sin y_1$ and $\cos y_1$ generate such an algebra. We therefore cover $h=(2+\sin y_1)I$ [by the periodic example](../../../results/gromov-42-curved-targets/lean/gromov/curved/background/periodic.lean#L105).

**For arbitrary smooth nondegenerate metrics**, we proved every case with $q>s_n$ through $n=10$. The [previous ranges](../../../results/gromov-42-curved-targets/lean/gromov/curved/reorder/range.lean#L17) cover $q\ge57$ at $n=10$. The [curved nonlinear module](../../../results/gromov-42-smooth-targets/lean/gromov/curved_nonlinear/ten_fifty_six_full.lean#L33) covers $10\to56$ and gives [smooth local openness and lifting](../../../results/gromov-42-smooth-targets/lean/gromov/curved_nonlinear/cases_result.lean#L45) in each proved case.

We also have a [compact target theorem](analytic.md) for all $n\ge1$ and $q>s_n$ if every target point admits a chart of the given atlas in which the metric is analytic at that point. The maps and input variations can be smooth. Compactness gives a common finite bound on the local orders.

## Proofs by case

* [Background.manifold](../../../results/gromov-42-curved-targets/lean/gromov/curved/background/manifold.lean) treats every $q>s_n$ for targets with a common family of chart extensions whose connection jets generate no infinite algebraically independent sequence.
* [CurveManifold](../../../results/gromov-42-curved-targets/lean/gromov/curved/curve_manifold.lean) treats every allowed one-manifold, every $q\ge2$ and every allowed target with an arbitrary smooth nondegenerate metric of any signature. The local formula uses orders $(4,1)$.
* [SurfaceManifold](../../../results/gromov-42-curved-targets/lean/gromov/curved/surface_manifold.lean) covers all surfaces for $q\ge4$ with arbitrary smooth nondegenerate target metric. The [four-dimensional proof](surfaces.md) gives a common finite order without a numerical bound.
* [Conormal.Reorder.range42](../../../results/gromov-42-curved-targets/lean/gromov/curved/reorder/range.lean) covers every allowed source and target and every such metric for $q>s_n$ when $r=q-s_n$ satisfies $n\le9$, $n\le3r+5$ or $n\le\min(4r+3,3r+8)$. The [formal displacement argument](slice.md) includes $4\to11$ and $5\to16$. The [quadratic argument](quadratic.md) includes $6\to22$ and $8\to38$. The [two-layer](symbol-pair.md) and [pencil](pencil.md) arguments add $7\to29$ and $9\to47$. The [projective ratio argument](mixed.md) adds $8\to37$, $10\to57$ and the remaining pairs on $n=2(q-s_n)+6$. The [adaptive choice of rows](many.md) and [four-row proof](overlap.md) extend the result to $n\le3(q-s_n)+5$. [Reordering the same triple](reorder.md) adds $15\to123$, $18\to175$, $19\to194$ and three infinite families. This gives no numerical bound for the order.
* [MinorSharp](../../../results/gromov-42-curved-targets/lean/gromov/curved/minor_sharp.lean) treats every allowed source and target and every such metric for $q\ge s_n+n+\lfloor(n-2)/2\rfloor$, where $s_n=n(n+1)/2$. The local formula uses orders $(4,1)$. This includes surfaces in dimension five and three-manifolds in dimension nine.
* [FreeManifold](../../../results/gromov-42-curved-targets/lean/gromov/curved/free_manifold.lean) treats every allowed source and target, every such metric and $q\ge n(n+1)/2+2n$. The local formula uses orders $(2,0)$.
* [Projective](../../../results/gromov-42-curved-targets/lean/gromov/curved/projective.lean) allows every source in the statement and every $q>n(n+1)/2$, with a restriction on the metric in a global chart. [Hemisphere](../../../results/gromov-42-curved-targets/lean/gromov/curved/hemisphere.lean) provides an example.
* [Manifold](../../../results/gromov-42-curved-targets/lean/gromov/curved/manifold.lean) treats every allowed source with target $\mathbb R^q$ and polynomial connection coefficients of arbitrary degree. [Exponential](../../../results/gromov-42-curved-targets/lean/gromov/curved/exponential.lean) gives an example outside the preceding cancellation in the given coordinates.

The [two-relation argument](conormal.md#the-two-normal-relations) closes $q=s_n+n-2$ for $n\ge4$. For $3\to7$ the count is exactly saturated, and a [double Poisson bracket](conormal.md#three-into-seven) rules out the final obstruction.

At $9\to46$ the [joint cubic and fourth derivative argument](coupled.md) reduces a failure to a persistent component of the graded module. Its [six local entries](torsion.md) have nonsingular bracket matrix and generate a nilpotent ideal of index at least three modulo the local annihilator. A [unique common root](orbit.md) permits a [second calculation](layer.md) which forces the same square to vanish. This closes the case.

## What must be proved

Let $\Phi_h(X)=X^*h$ with $h$ any smooth nondegenerate symmetric metric on a target $N^q$. For **each** such $h$, find a strong Whitney-open dense family of maps $M^n\to N^q$ and operators $R_X$ with
$$
d\Phi_h(X)[R_Xg]=g.
$$
The rule must be smooth in a finite jet of $X$ and linear in a finite jet of $g$. Both orders are common to the family. The output transforms as a tangent vector along $X$ in all target charts. The definition allows indefinite signature. A generic assertion about pairs $(h,X)$ would leave individual metrics untreated.

## The linearization

Write $U_i=\partial_iX$, $W=h(X)V$ in matrix coordinates. [Variation](../../../results/gromov-42-curved-targets/lean/gromov/curved/variation.lean) differentiates the actual pullback along $X+tV$ and gives
$$
d\Phi_h(X)[V]_{ij}
=U_i\cdot\partial_j W+U_j\cdot\partial_i W
-K_h(X)(U_i,U_j,V),
$$
where $K_h(u,v,w)=Dh[u]\,(v,w)+Dh[v]\,(u,w)-Dh[w]\,(u,v)$. The last term records exactly what lowering the variation leaves over.

[Dual](../../../results/gromov-42-curved-targets/lean/gromov/curved/dual.lean) obtains smooth index raising from nondegeneracy. This does not require that the source metric be invertible. Null velocities are allowed in indefinite signature.

## The line with an arbitrary smooth target metric

Write $u=X'$, $a=u'$, and $w=a+\Gamma_X(u,u)$, the covariant acceleration in the given chart. By the formula above, for $V=h(X)^{-1}W$,
$$
\tfrac12 d\Phi_h(X)[V]=(u\cdot W)'-w\cdot W.
$$
To prescribe $2f$, try $W=(fQ)'+fA$. It suffices to solve three algebraic equations.
$$
u\cdot Q=0,\qquad
u\cdot A=(w+a)\cdot Q,\qquad
w'\cdot Q-w\cdot A=1.
$$
Indeed, the first two imply $u\cdot W=w\cdot(fQ)$. Differentiating cancels every derivative of $fQ$ in the metric equation, leaving $f$ by the third identity. See [CurveVariation](../../../results/gromov-42-curved-targets/lean/gromov/curved/curve_variation.lean) and [CurveInverse](../../../results/gromov-42-curved-targets/lean/gromov/curved/curve_inverse.lean).

For an ordered pair $(i,j)$, put $Z=u_i e_j-u_j e_i$, $F=w\cdot Z$, $B=(w+a)\cdot Z$ and $H=u_i w'\cdot Z-w_iB$. Two candidate pairs $(Q,A)$ satisfy the first two equations. The pair $(0,-Z)$ gives $F$ in the third, and $(u_i Z,B e_i)$ gives $H$. Weight each by its own output, sum over all pairs, then divide by $d=\sum_{ij}(F^2+H^2)$. This gives one formula wherever $d\ne0$. [CurveAlgebra](../../../results/gromov-42-curved-targets/lean/gromov/curved/curve_algebra.lean) proves the identities. The test uses three derivatives of $X$. Taking $(fQ)'$ uses one more. [CurveReader](../../../results/gromov-42-curved-targets/lean/gromov/curved/curve_reader.lean) gives a smooth rule on the open domain of the actual Fréchet derivative arrays and proves agreement with the variation.

**Why one curve can pass the test everywhere.** If $u=0$, two distinct velocity components vanish. Otherwise choose $u_i\ne0$ and $j\ne i$. At a bad jet both $F$ and $H$ vanish. Varying $a_j$ changes $F$ at rate $u_i$. Varying $X'''_j$ fixes $F$ and changes $H$ at rate $u_i^2$. Thus each bad jet lies on a regular zero locus of two scalar functions. [CurveRank](../../../results/gromov-42-curved-targets/lean/gromov/curved/curve_rank.lean) checks this including the zero-velocity branch. [CurveDirections](../../../results/gromov-42-curved-targets/lean/gromov/curved/curve_directions.lean) supplies a common finite family spanning all jets through order three, including the value. [CurveAvoid](../../../results/gromov-42-curved-targets/lean/gromov/curved/curve_avoid.lean) uses the Hausdorff dimension argument in [Avoid](../../../methods/lean/gromov/avoid.lean) to get dense parameters avoiding the bad jets on the **entire** line. [Whitney](../../../results/gromov-42-curved-targets/lean/gromov/curved/whitney.lean) localizes the perturbations so even windows whose tolerances shrink at infinity are respected.

[Curves](../../../results/gromov-42-curved-targets/lean/gromov/curved/curves.lean) first gives the result on the line. The final chart argument below covers maps crossing any number of target charts.

## A cancellation in arbitrary source dimension

Suppose $hT=\rho I$ for a smooth field of linear maps $T$ and nowhere-zero scalar $\rho$, with
$$
K_h(u,v,Tw)=D\rho[u]\,(v\cdot w)+D\rho[v]\,(u\cdot w).
$$
Then the product rule cancels the last term. Given the [Euclidean inverse](../../../results/de-leo-smooth-openness/lean/gromov/joint.lean) $R_X^0$, the curved inverse is
$$
R_X^h g=T(X) R_X^0\big(g/\rho(X)\big).
$$
[Gauge](../../../results/gromov-42-curved-targets/lean/gromov/curved/gauge.lean) proves the identity and [Jet](../../../results/gromov-42-curved-targets/lean/gromov/curved/jet.lean) handles differentiating the rescaled input, so the formula still meets the uniform finite-jet requirement.

For $D=1+y\cdot y$, use
$$
h_y=\frac{I}{D}-\frac{yy^\top}{D^2},\qquad \rho=D^{-1},\qquad T=I+yy^\top.
$$
[Sphere](../../../results/gromov-42-curved-targets/lean/gromov/curved/sphere.lean) proves both coverage of the open upper hemisphere and the metric formula by differentiating $y\mapsto (1,y)/\sqrt D$ into the unit sphere. The theorem `Round.hemisphere` is stated for the explicit metric on $\mathbb R^q$. It has no assertion about maps crossing a hemisphere boundary.

To test the scope of the formula, take $h_y=(1+y_1+y_1^2)I$ in a fixed chart, $n=2,\ q=4$. At zero, $T=\rho I$. Testing $u=v=e_0,\ w=e_1$ gives $-\rho(0)=0$, which is impossible. `Conformal.at_threshold` verifies the obstruction to this gauge in these coordinates.

## Toward the general problem

Formally transposing the lowered equation, with $E$ a symmetric density, suggests the rows
$$
F^a=\partial_i(E^{ij}U_j^a)+\Gamma^a_{bc}(X)U_i^bU_j^c E^{ij}.
$$
The following Lean lemmas treat this leading term and a concrete polynomial model. For arbitrary smooth ambient coefficients the arguments below leave the low-codimension cases in source dimensions ten and higher open.

* [Prolong](../../../results/gromov-42-curved-targets/lean/gromov/curved/prolong.lean) tracks the coefficient of $E(0)$ after $\alpha$ derivatives. It is $X^a_{\alpha+ij}$ plus terms of map order at most $|\alpha|+1$. The argument admits arbitrary lower terms satisfying its explicit bounds.
* [Symbol](../../../results/gromov-42-curved-targets/lean/gromov/curved/symbol.lean) takes the box of side $k=(s+1)n+1$, $s=n(n+1)/2$. There are $qk^n>s(k+1)^n$ equations versus density variables. For a left dependence $c$ and a kernel vector $e$, differentiation gives $c(\delta A)e=0$. If some density value is nonzero and the indicated map jets can vary independently, a leading row and slot select a derivative for which exactly one nonzero product survives. This contradiction proves recovery of the values.
* [LiftRows](../../../results/gromov-42-curved-targets/lean/gromov/curved/lift_rows.lean) clears denominators. [Weights](../../../results/gromov-42-curved-targets/lean/gromov/curved/weights.lean) and [Descent](../../../results/gromov-42-curved-targets/lean/gromov/curved/descent.lean) work at a minimal prime invariant under all total derivatives. A finite list of vanishing coefficients multiplying derivatives of order at most $b$ receives weight $b+1$. Each differentiation spends at most one unit. High-weight products annihilate the values by minimality and finite generation of the list of derivatives through order $b$. Substitution reduces the weight needed by one until the unit annihilates the values.
* [Exclusion](../../../results/gromov-42-curved-targets/lean/gromov/curved/exclusion.lean) combines the arguments. A minimal prime of the multiplier ideal cannot be both invariant and free in all the specified map jets of order at least two.

## Polynomial corrections

[Stack](../../../results/gromov-42-curved-targets/lean/gromov/curved/stack.lean) proves a determinant identity for general rows $H^a_{ij}E^{ij}+U^a_j D_iE^{ij}$. If $w$ clears every value $E^{ij}$ modulo the differentiated equations, then $wH^a_{ij}E^{ij}$ also vanishes there. Subtracting the weighted equations from the differentiated products gives $U^a_j(D_iw)E^{ij}=0$ in the quotient. The normal equations still contain the whole of $H$. For a matrix of combinations of the normal rows and gradient rows for $f$, with determinant $\Delta$, the lemma `Stack.minor_power` gives
$$
f^m\in I\quad\Longrightarrow\quad\Delta^{2m}\in I.
$$
This avoids dividing by a vanishing multiplier. `Stack.obstruction` carries it to a minimal component after contraction to a smaller coefficient ring.

[Polynomial](../../../results/gromov-42-curved-targets/lean/gromov/curved/polynomial.lean) realizes both tests on the same formal adjoint. Its correction $J^a_{ij}(X,dX)$ is **any** polynomial of these arguments, with $H^a_{ij}=\partial_i\partial_jX^a+J^a_{ij}$. In particular one may take $J^a_{ij}=\Gamma^a_{bc}(X)U_i^bU_j^c$ when the connection coefficients are polynomial. The degree in the entries is unrestricted.

* [Seed](../../../results/gromov-42-curved-targets/lean/gromov/curved/seed.lean) proves that the ideal of multipliers contains a nonzero polynomial. Otherwise the zero ideal would be a free invariant minimal prime. The witness works before specialization.
* [Fiber](../../../results/gromov-42-curved-targets/lean/gromov/curved/fiber.lean) proves a different quantifier order. Fix any value and first derivative of $X$. After specializing the finite matrix, all density **values** can be recovered for generic higher derivatives by a polynomial combination divided by a nonzero polynomial. The coefficients can depend on the chosen first jet. This need not be the restriction of any identity valid nearby. Indeed the statement even allows $dX=0$, where the actual metric differential at the point is zero.
* [Transpose](../../../results/gromov-42-curved-targets/lean/gromov/curved/transpose.lean) and [Patch](../../../results/gromov-42-curved-targets/lean/gromov/curved/patch.lean) turn a true polynomial multiplier into a finite-jet right inverse on its nonvanishing locus. The exact operator is the flat variation minus $\sum_r(J^r_{ij}+J^r_{ji})W_r$. [Degenerate](../../../results/gromov-42-curved-targets/lean/gromov/curved/degenerate.lean) proves that when $dX=0$ and $J$ vanishes there, **every** true multiplier vanishes for all higher jets. Together with `fiber_rows` this rules out commuting the specialization with the construction of the differential inverse.
* [RealJets](../../../results/gromov-42-curved-targets/lean/gromov/curved/real_jets.lean) interpolates arbitrary finite coordinate jets by smooth maps. Given a nonzero denominator and one specified point, a line of perturbations through any smooth map avoids its zeros at that point except at finitely many parameter values.
* [Connection](../../../results/gromov-42-curved-targets/lean/gromov/curved/connection.lean) instantiates the construction with $J^r_{ij}=\Gamma^r_{ab}(X)U_i^aU_j^b$. `Poly.local_inverse` assumes a smooth symmetric chart metric, a smooth right inverse to index lowering, and polynomial connection coefficients satisfying the Koszul identity. It gives a common finite-jet rule on every open patch satisfying the test. The perturbation direction may depend on the point.

## From a point to the whole map

[Generic](../../../results/gromov-42-curved-targets/lean/gromov/curved/generic.lean) proves `Poly.generic_inverse` on $\mathbb R^n\to\mathbb R^q$ under the same `Connection` hypothesis. Fix the polynomials first. The proof constructs a single denominator and one finite-order rule for **all** maps in a strong Whitney-open dense family. It gives existence of a finite order, with no numerical estimate. Here is why the pointwise argument extends.

1. Work with the entire multiplier ideal $I$ in the polynomial ring on all map derivatives, **including** $X$ itself. Fix up to $n$ forbidden coordinates $B$. Suppose a minimal prime over $I$ left the other coordinates algebraically independent. [Omission](../../../results/gromov-42-curved-targets/lean/gromov/curved/omission.lean) proves that then there would be a last active order $a$. Some relation $f=0$ has a nonzero partial at order $a$, and each higher layer is freely variable by field derivations fixing the lower orders. Existence of a relation uses `seed`.
2. Symmetrizing $J$ leaves the actual rows unchanged. After the shear $H=X''+J(X,X')$, the space of differential relations of $(U,H)$ still has dimension at most $|B|$ by [Tilt](../../../results/gromov-42-curved-targets/lean/gromov/curved/tilt.lean). Write $Z(E,v)=H:E+Uv$ and $g=d_H f$. The [two-jet argument](../../../results/gromov-77-microflexibility/lean/gromov/differential.lean) implies full first rank and an injective stack $(Z(E,v),E\xi)$ for some fixed direction $\xi$. [StackBridge](../../../results/gromov-42-curved-targets/lean/gromov/curved/stack_bridge.lean) forbids injectivity at $g$ on the minimal component.
3. For $a\ge2$ the free next layer moves $g$ in direction $\xi$ while fixing $Z$. Differentiating a putative kernel vector repeatedly gives the [finite-dimensional chain contradiction](../../../results/gromov-77-microflexibility/lean/gromov/chain.lean), as applied in [CovariantMotion](../../../results/gromov-42-curved-targets/lean/gromov/curved/covariant_motion.lean).
4. **The low orders need a different argument.** Set $c_r=\partial f/\partial U^r$. A rank-one change $\delta X''_r=u\otimes u$ fixes the first jet and gives $\delta g=u(c_r\cdot u)$. Therefore $c_r\cdot g=0$ implies $c_r=0$ by differentiating with $u$ equal to each coordinate vector. Also $g\ne0$, using first-derivative variations when $a=0$. Given a nonzero kernel vector, $E\ne0$ and $Eg=0$. Choose $w$ with $w^TEw\ne0$. For $c_r\ne0$, subtract $(c_r\cdot w)/(c_r\cdot g)$ times $g$ from $w$. The resulting $u$ keeps the quadratic value and satisfies $c_r\cdot u=0$. For $c_r=0$ take $u=w$. Differentiating the kernel equations now forces the range of the stack to contain every $(e_r,0)$. Its second projection is surjective since $g\ne0$. This contradicts $s_n+n<q+n$. See [NullTest](../../../results/gromov-42-curved-targets/lean/gromov/curved/null_test.lean), [HessianFreedom](../../../results/gromov-42-curved-targets/lean/gromov/curved/hessian_freedom.lean) and [LowOrder](../../../results/gromov-42-curved-targets/lean/gromov/curved/low_order.lean).
5. [Avoids](../../../results/gromov-42-curved-targets/lean/gromov/curved/avoids.lean) now gives a nonzero multiplier avoiding **any** $n$ prescribed coordinates. A finite list suffices. Whenever the forbidden set hits the current witness, branch on which of its finitely many variables was hit. The remaining budget falls by one. [Certificate](../../../results/gromov-42-curved-targets/lean/gromov/curved/certificate.lean) sums squares of the resulting witnesses and differentiates at their zeros to obtain $n+1$ equations with a triangular, invertible Jacobian minor. Each bad jet lies on one of finitely many such regular pieces.
6. [Transverse](../../../results/gromov-42-curved-targets/lean/gromov/curved/transverse.lean) applies a single finite parameter family to avoid all bad points simultaneously. [Whitney](../../../results/gromov-42-curved-targets/lean/gromov/curved/whitney.lean) localizes on compact patches for strong Whitney density. [Generic](../../../results/gromov-42-curved-targets/lean/gromov/curved/generic.lean) then uses the actual linearized metric equation and index raising.

### Arbitrary source manifolds

[Source](../../../results/gromov-42-curved-targets/lean/gromov/curved/source.lean) works in a locally finite cover of an arbitrary allowed $M$. A compactly supported perturbation in each chart enforces the condition on its inner compact set. Each new step preserves the preceding tests and the original Whitney window. Local stationarity gives a smooth limit. [Transport](../../../results/gromov-42-curved-targets/lean/gromov/curved/transport.lean) verifies the tensor transformation of the correction, and [Assembly](../../../results/gromov-42-curved-targets/lean/gromov/curved/assembly.lean) applies a smooth partition $\rho_i$ to the **input** tensor $g$ before solving. Summing the local outputs now gives $\sum_i\rho_i g=g$ after applying the lowered equation. [Manifold](../../../results/gromov-42-curved-targets/lean/gromov/curved/manifold.lean) raises the output index with the metric inverse and checks a single smooth finite-order formula in every source chart.

For example, take $h_y=e^{y_j}I$. For the fixed coordinate vector $e_j$, the symmetric Christoffel term is
$
\Gamma(u,v)=\tfrac12\left(u_jv+v_ju-(u\cdot v)e_j\right).
$
[Exponential](../../../results/gromov-42-curved-targets/lean/gromov/curved/exponential.lean) stores the equivalent unsymmetrized term $u_jv-\tfrac12(u\cdot v)e_j$ because the adjoint uses both orders. It proves nondegeneracy and the connection law and rules out the scalar gauge in the same chart by testing two distinct coordinate axes at zero. `Exponential.four` combines this obstruction with generic simultaneous inversion at $n=2,\ q=4$.

## Arbitrary smooth metrics and the generic free range

Take $q\ge s_n+2n$. In a chart write $H_{ij}=X_{ij}+\Gamma(X)(U_i,U_j)$ and let $Z$ have the $n+s_n$ columns $U_i,H_{ij}$ for $i\le j$. On the open set where these columns are independent solve
$
Z^\top W=(0,-g/2),\qquad V=h(X)^{-1}W.
$
The auxiliary Gram matrix $Z^\top Z$ is positive definite in coordinate space, even for an indefinite ambient metric. [FreeGram](../../../results/gromov-42-curved-targets/lean/gromov/curved/free_gram.lean) makes the choice of $W$ smooth. Differentiating $U_i\cdot W=0$ gives $U_i\cdot\partial_jW=-X_{ij}\cdot W$. [FreeIdentity](../../../results/gromov-42-curved-targets/lean/gromov/curved/free_identity.lean) uses the Koszul identity to obtain $d\Phi_h[V]_{ij}=-2H_{ij}\cdot W$. This is the classical free-map calculation in [Gromov's survey, p. 41](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=41).

To see why the test can hold everywhere, normalize a putative dependence $Zb=0$ by setting one coefficient $b_l=1$. The incidence map $(p,x,b)\mapsto (Zb,b_l-1)$ onto $q+1$ coordinates is a submersion at a zero. The parameter $p$ independently varies all two-jet components. Vary a Hessian entry with nonzero coefficient, or a first derivative if all Hessian coefficients vanish. Varying $b_l$ gives the last coordinate. The dimension in addition to the parameter space is bounded by $n+(n+s_n)-(q+1)<0$. [Incidence](../../../results/gromov-42-curved-targets/lean/gromov/curved/incidence.lean) and [FrameDensity](../../../results/gromov-42-curved-targets/lean/gromov/curved/frame_density.lean) implement simultaneous avoidance. [FreeManifold](../../../results/gromov-42-curved-targets/lean/gromov/curved/free_manifold.lean) applies the chart theorem below.

## Using derivatives at a loss of rank

[MinorManifold](../../../results/gromov-42-curved-targets/lean/gromov/curved/minor_manifold.lean) lowers the sufficient dimension to $q\ge d+\lfloor n/2\rfloor$, where $d=n+s_n$. It applies to every smooth nondegenerate ambient metric, including indefinite ones.

Write $Z$ as above. The exact equation from [MinorIdentity](../../../results/gromov-42-curved-targets/lean/gromov/curved/minor_identity.lean) is
$
d\Phi_h[V]_{ab}=\partial_a(U_b\cdot W)+\partial_b(U_a\cdot W)-2H_{ab}\cdot W,\qquad W=h(X)V.
$
Replace column $i$ of $Z$ by the ambient coordinate vector $e_r$ to get $T$. Set
$
f_{ir}=\det(Z^\top T),\qquad P_{ir,t}=T\operatorname{adj}(Z^\top T)e_t.
$
Then $Z^\top P_{ir,t}=f_{ir}e_t$ even at a singular frame. For $p=(i,r,j)$ let $B_j(U_l)=0$ and $B_j(H_{ab})=\delta_{aj}e_b+\delta_{bj}e_a$. For each $p$ append the row $(\partial_{B_j(t)} f_{ir})_t$ to $Z$ to form $S$. See [MinorGram](../../../results/gromov-42-curved-targets/lean/gromov/curved/minor_gram.lean), [MinorCramer](../../../results/gromov-42-curved-targets/lean/gromov/curved/minor_cramer.lean) and [MinorStack](../../../results/gromov-42-curved-targets/lean/gromov/curved/minor_stack.lean).

Where $S$ has independent columns, use its Gram matrix to solve $S^\top(w,c)=(0,-g/2)$. Put
$
W=w-\sum_{p=(i,r,j)}\left(2c_p P_{ir,U_j}+
\sum_{a\le b}(\partial_{B_j(H_{ab})} c_p)P_{ir,H_{ab}}\right).
$
The first moments are $U_j\cdot W=-2\sum_{i,r} c_{irj} f_{ir}$. Differentiating gives a term involving $\partial c$ and a term involving $\partial f$. The former cancels exactly against the second part of the correction in $-2H_{ab}\cdot W$. The latter supplies precisely the appended rows of $S$. [MinorCancel](../../../results/gromov-42-curved-targets/lean/gromov/curved/minor_cancel.lean) verifies this identity. [MinorRead](../../../results/gromov-42-curved-targets/lean/gromov/curved/minor_read.lean) and [MinorFormula](../../../results/gromov-42-curved-targets/lean/gromov/curved/minor_formula.lean) use up to four derivatives of $X$ and one of $g$. The common chart interface pads both arrays to order four.

### Why the test holds everywhere on a generic map

The velocity columns are generically independent since $q\ge 2n$. At a failure of the enlarged test take $Sb=0$ with $b_i=1$. The Hessian part of $b$ is nonzero. There are two possibilities.

1. If $Z$ has another independent relation, choose $c\ne0$ with $c_i=0$ and $Zc=0$.
2. Otherwise row $i$ of $\operatorname{adj}(Z^\top Z)$ is a nonzero multiple of $b$. Multiplying its transpose by $Z$ gives the vector $(f_{ir})_r$. For some $j$, the vector $\xi=\sum_t b_t B_j(t)$ is nonzero. The appended equations say $\partial_\xi f_{ir}=0$ for every $r$. Differentiating the vector identity, rescaling and subtracting a multiple of $b$ gives $Zc+(\partial_\xi Z)b=0$ with $c_i=0$.

Both incidence systems include $Zb=0$, $b_i=1$ and $c_i=0$. Each has $2q+2$ independent scalar equations in the perturbation parameters and $n+2d$ more variables $(x,b,c)$. In the first system vary two columns of $Z$ independently. In the second, set $Z$ by varying the two-jet first. Vary just the third derivatives to set $(\partial_\xi Z)b$. The contraction is onto because the product of the nonzero Hessian polynomial of $b$ with the nonzero linear polynomial of $\xi$ has a nonzero leading coefficient. [MinorCubic](../../../results/gromov-42-curved-targets/lean/gromov/curved/minor_cubic.lean) checks this with symmetric indices. [MinorMotion](../../../results/gromov-42-curved-targets/lean/gromov/curved/minor_motion.lean) and [MinorIncidence](../../../results/gromov-42-curved-targets/lean/gromov/curved/minor_incidence.lean) verify submersion. Since $n+2d<2q+2$, projection to the parameters has empty interior by the Hausdorff dimension bound. [MinorAvoid](../../../results/gromov-42-curved-targets/lean/gromov/curved/minor_avoid.lean) and [MinorTest](../../../results/gromov-42-curved-targets/lean/gromov/curved/minor_test.lean) give simultaneous avoidance using one finite family on each open domain.

### One more independent equation

[MinorImproved](../../../results/gromov-42-curved-targets/lean/gromov/curved/minor_improved.lean) gives $q\ge d+\lfloor(n-1)/2\rfloor$ with exactly the same inverse. For $n\ge2$ write $E$ for the symmetric matrix whose $j$th column is the vector $\xi_j=\sum_t b_t B_j(t)$. Pick $j$ with $\xi_j\ne0$ and $k\ne j$.

* For a second relation normalize another component $c_l=1$. Scaling $c$ changes this coordinate while preserving the previous equations at the zero.
* For a simple relation, if $E_{jj}=0$ use that equation. If $E_{jj}\ne0$ and the $(j,k)$ principal minor vanishes, use that determinant instead. It changes when $E_{kk}$ varies. Subtract a multiple of $b$ from the variation to preserve $b_i=1$. The equation is homogeneous and vanishes at $b$, so this does not change its derivative. Offset the changes to the first two vector equations by varying the jets. See [MinorPlane](../../../results/gromov-42-curved-targets/lean/gromov/curved/minor_plane.lean) and [MinorOffset](../../../results/gromov-42-curved-targets/lean/gromov/curved/minor_offset.lean).
* If the minor is nonzero, $\xi_j,\xi_k$ are independent. [MinorSeparate](../../../results/gromov-42-curved-targets/lean/gromov/curved/minor_separate.lean) moves $(\partial_{\xi_k}Z)b$ to any prescribed first variation while keeping $Z$ and $(\partial_{\xi_j}Z)b$ fixed to first order. Choose a variation outside the image of $Z$. At least one of the conditions $\partial_{\xi_k}f_{ir}=0$ then has nonzero derivative. [MinorTransverse](../../../results/gromov-42-curved-targets/lean/gromov/curved/minor_transverse.lean) proves this by differentiating the adjugate identity.

[MinorCover](../../../results/gromov-42-curved-targets/lean/gromov/curved/minor_cover.lean) and [MinorDense](../../../results/gromov-42-curved-targets/lean/gromov/curved/minor_dense.lean) now have $2q+3$ equations for $n+2d$ auxiliary variables. For $n=2,\ q=5$ these counts are $13$ and $12$. At $q=4$ the frame has five columns and four rows. Every signed replacement determinant in this construction vanishes identically, so none of its derivatives can supply the missing row.

### Keeping the whole gradient

[MinorSharp](../../../results/gromov-42-curved-targets/lean/gromov/curved/minor_sharp.lean) proves a further improvement. For $n\ge2$ the bound is
$
q\ge d+\lfloor(n-2)/2\rfloor.
$
This gives $q\ge9$ for three-manifolds. The test and inverse stay the same.

At a simple dependence a component $f_{ir}$ has nonzero first variation in a direction moving $Zb$ outside the image of $Z$. Two variations agreeing on $b$ have the same effect. Their difference preserves the relation on a whole line. For each nonzero source direction $u$, cubic perturbations fixing the second jet can prescribe $(\delta\partial_u Z)b$. Consequently no nonzero linear functional kills the variations of $g=\nabla f_{ir}$. [MinorJointGradient](../../../results/gromov-42-curved-targets/lean/gromov/curved/minor_joint_gradient.lean) obtains freedom of the whole pair $(Z,g)$.

The bad equations include $Zb=0$, $b_i=1$ and $Eg=0$. If $g=0$ use those $n$ zero coordinates. Otherwise symmetric variations of $E$ move $Eg$ onto $\mathbb R^n$. We can renormalize $b$ and compensate the change in $Zb$ by varying $Z$. [MinorFull](../../../results/gromov-42-curved-targets/lean/gromov/curved/minor_full.lean) verifies $q+1+n$ independent equations against $d+n$ extra variables. For two relations [MinorLoss](../../../results/gromov-42-curved-targets/lean/gromov/curved/minor_loss.lean) normalizes a full two-by-two pivot to the identity, giving $2q+4$ equations against $2d+n$ variables. Both inequalities are strict exactly when $q\ge d$ and $2(q-d+2)>n$. [MinorLossDense](../../../results/gromov-42-curved-targets/lean/gromov/curved/minor_loss_dense.lean) combines the two counts.

[MinorLimits](../../../results/gromov-42-curved-targets/lean/gromov/curved/minor_limits.lean) explains where this test stops. If $q<d$, every replacement determinant is identically zero. At a double dependence every first variation vanishes too. Split the variation into one fixing the first relation and one fixing the second, then use linearity. In either case the extra rows cannot repair the rank. This is a limitation of the particular test. The [surface proof](surfaces.md) already succeeds with $q<d$ by a different argument.

## Moving between arbitrary charts

[AtlasLocal](../../../results/gromov-42-curved-targets/lean/gromov/curved/atlas_local.lean) packages the remaining coordinate problem. For each smooth nondegenerate metric on $\mathbb R^q$, give an open test on jets of order $k$, a smooth linear rule on tensor jets of order at most $k$, and a proof of the equation on every open domain meeting that test. For each starting map on each open domain, require a finite family of perturbations with dense parameters meeting the test everywhere. The order $k$ is uniform across metrics in this sufficient criterion. It is a stronger hypothesis than the conclusion of item 42.

* [AtlasReduction](../../../results/gromov-42-curved-targets/lean/gromov/curved/atlas_reduction.lean) extends each metric germ to a nonsingular metric on the entire coordinate space. A bump function $\chi$ equals one near the chart center $z$ and vanishes outside a ball inside the chart. Sample the coefficient matrix at $(1-\chi(y))z+\chi(y)y$. This keeps the signature and the original germ. No global embedding or global coordinate system is used.
* [AtlasBoxes](../../../results/gromov-42-curved-targets/lean/gromov/curved/atlas_boxes.lean), [AtlasOpen](../../../results/gromov-42-curved-targets/lean/gromov/curved/atlas_open.lean) and [AtlasDense](../../../results/gromov-42-curved-targets/lean/gromov/curved/atlas_dense.lean) handle strong Whitney genericity. The source and target each have locally finite covers by nested compact chart pieces. Around the graph of any starting map, choose smaller boxes so a nearby pair $(x,f(x))$ can only enter compact pieces on a finite list for that box. Test all those pairs. Perturbations in one target chart retain control of the jets in the other active charts. Compact support gives a locally stationary limit.
* For smooth partitions $\rho_i$ and $\sigma_j$ on source and target, apply the local inverse to $\rho_i(\sigma_j\circ f)g$. Transform the resulting tangent vectors to a common target chart and sum. [AtlasTarget](../../../results/gromov-42-curved-targets/lean/gromov/curved/atlas_target.lean) derives target covariance by differentiating the tensor law. This accounts for both Hessian terms of the transition. [AtlasTerm](../../../results/gromov-42-curved-targets/lean/gromov/curved/atlas_term.lean) obtains exactly the weighted right hand side. The two partitions sum to one.
* [Substitute](../../../results/gromov-42-curved-targets/lean/gromov/curved/substitute.lean) and [SubstituteLinear](../../../results/gromov-42-curved-targets/lean/gromov/curved/substitute_linear.lean) implement the chain rule for arbitrary finite derivative arrays. [AtlasData](../../../results/gromov-42-curved-targets/lean/gromov/curved/atlas_data.lean) includes derivatives of both weights inside the datum. The resulting rule vanishes off the closed supports even on arrays that are not jets of actual functions. [AtlasSum](../../../results/gromov-42-curved-targets/lean/gromov/curved/atlas_sum.lean) freezes both support lists locally. [AtlasInverse](../../../results/gromov-42-curved-targets/lean/gromov/curved/atlas_inverse.lean) proves smoothness of the formula, its tangent transition law and the inverse equation. One can pad the shorter of the map and datum arrays with unused derivative orders.

[AtlasFamily](../../../results/gromov-42-curved-targets/lean/gromov/curved/atlas_family.lean) connects a fixed perturbation family on all of $\mathbb R^n$ to this local criterion. Countably many compact patch tests give a dense intersection by Baire's theorem. For inversion, extend any good germ to a global smooth map, choose a small dense-family perturbation making the extension good everywhere, and turn the perturbation off on a smaller ball. Openness protects the transition annulus. [CurveManifold](../../../results/gromov-42-curved-targets/lean/gromov/curved/curve_manifold.lean) uses this step with $k=4$ and the curve formula.

## Singular jets for smooth connections

[The conormal argument](conormal.md) excludes persistent components and stationary covectors at every bad prime with too few independent positive map-jet conditions when $n\ge2$ and $q\ge n+s_n-1$. [UniformSolver](../../../results/gromov-42-curved-targets/lean/gromov/curved/uniform_solver.lean) turns the resulting finite tests into a coordinate solver. This proves [Conormal.manifold](../../../results/gromov-42-curved-targets/lean/gromov/curved/uniform_manifold.lean).

## What remains

We proved in [the exact reduction](../../../methods/lean/gromov/unification/background.lean#L63) that the full conjecture is equivalent to proving inversion for **metrics outside our chart criterion** in the following dimension range. With $r=q-s_n$ we need

$$
n\ge10,\qquad 1\le r\le\left\lfloor\frac{n-6}{3}\right\rfloor,\qquad
(n\ge4r+4\ \text{or}\ n\ge3r+9).
$$

The [new reduction](../../../results/gromov-42-smooth-targets/lean/gromov/curved_nonlinear/next42.lean) further removes $10\to56$, $12\to80$, $16\to139$ and [whole ranges](../nonlinear/next42.md). For $n\ge10$ and $r\ge1$ this includes $n\le2r+8$. For $r\ge2$ we also have the region satisfying $n\le4r+4$, $n<3(r+3)$ and $n\le2r+10$ together. The first remaining pairs for arbitrary smooth metrics are $11\to67$, $12\to79$ and $13\to92$. At $20\to214$ we can exclude persistence alone. See [the precise predicate](../../../results/gromov-42-smooth-targets/lean/gromov/curved_nonlinear/next42/statement.lean).

The difficulty is uniform control of exceptional jets after **fixing** an arbitrary smooth metric. Even a prime equation $bX-a=0$ can lose its constraint on $X$ at $a=b=0$. A bound on the number of independent map variables at a generic component need not bound it on a special fiber. One needs enough independent conditions there for simultaneous avoidance on an entire $n$-manifold with a uniform order for the chart argument. The polynomial argument avoids this specialization because it works in a ring of map variables with the connection coefficients fixed from the outset.

[Every minimal prime](../../../results/gromov-42-curved-targets/lean/gromov/curved/degeneration/boundary.lean) over the universal multiplier ideal has enough map tests throughout the remaining range. At any exceptional prime $P$ with too few tests, each underlying minimal prime would have to undergo an [infinite loss of independence](degeneration.md). Above any fixed order there would be countably many polynomials in the target coefficients alone, algebraically independent on the underlying component, all zero at $P$ with diagonal Jacobian and nonzero diagonal entries. [Joint](../../../results/gromov-42-curved-targets/lean/gromov/curved/degeneration/joint.lean) identifies this prime with the one carrying the symbol obstruction. The [dilation argument](dilation.md) reduces the persistent alternative to testing a universal multiplier at a flat connection.

Run `./verify.sh curved` from `math`. The audit prints the conjecture separately from the theorem roots.
