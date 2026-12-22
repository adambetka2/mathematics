# Nonlinear PDEs to try next

These are research directions based on the verified results. The first entry has formal and actual deformation results. For a curved target, [the conormal argument](../../results/gromov-42-curved-targets/lean/Gromov/Curved/Overlap/Range.lean) gives a finite-order right inverse at the linearized level for $q>s$ when $n\le3(q-s)+5$, where $s=n(n+1)/2$. The remaining entries describe proposed deductions or tests. The full curved-target conjecture is still unsettled in this project.

Write $\Phi(X)=(dX)^\top dX$ and $L_X=d\Phi(X)$. The available Euclidean tool is a simultaneous differential inverse $R_X$ at regular maps when $q>s$, together with local openness and [short lifting](../geometry/micro/lifting.md).

## 1. Isometric bending with prescribed initial velocity

Given $L_XV=0$, can one construct an actual path with $\Phi(X_t)=\Phi(X)$, $X_0=X$ and $\dot X_0=V$? For $X_t=X+tV+t^2W+\cdots$ the first correction solves
$$
L_X W=-\Phi(V).
$$
[Formal.bending](../../results/gromov-77-microflexibility/lean/Gromov/Lifting/Formal.lean) handles all orders. [Bending.generic](../../results/gromov-77-microflexibility/lean/Gromov/Lifting/Velocity.lean) also gives actual paths on $\mathbb R^n$ for compact families of compactly supported velocities at regular maps.

[Paths.generic](../../methods/lean/Gromov/Bendings/Manifold.lean) now treats the allowed source manifolds, including compact supports meeting several charts. For compact families with a common compact support bound, [Paths.iff_path](../../methods/lean/Gromov/Bendings/Necessary.lean) identifies the kernel of $L_X$ with the possible smooth initial velocities of exact isometric paths. The right difference quotients converge in every spatial order on compact chart sets. [Paths.local_paths](../../methods/lean/Gromov/Bendings/Conclusion.lean) also realizes each local velocity near a chosen compact set.

The [same construction](../geometry/methods/bendings.md) prescribes $\Phi(X_t)=\Phi(X)+tL_XV+t^2H$ for an arbitrary compactly supported smooth symmetric $H$. Each chart adds its share of $t^2(H-\Phi(V))$ to the current metric. The finite sum of corrections is $O(t^{3/2})$ in every spatial order. For curved targets a next step is to combine [linearized gluing](../../methods/lean/Gromov/Bendings/Splice.lean) with a uniform local estimate that controls the extra derivatives of the target metric.

## 2. Partial isometries

Prescribe $dX(u)\cdot dX(v)=g_H(u,v)$ for $u,v$ in a rank-$r$ subbundle $H\subset TM$. In the existing range $q>s$, extend a small change of $g_H$ using a fixed smooth projection onto $H$ and solve for the full metric. The interesting lower-dimensional test is whether the $r(r+1)/2$ horizontal components suffice to predict a new threshold. The brackets of a nonintegrable distribution enter the prolonged equations. Start with a contact plane field in dimension three. See [D’Ambra, De Leo and Loi](https://arxiv.org/abs/1007.3024).

## 3. Prescribed volume density of an immersion

For a fixed reference metric $g_0$, prescribe
$$
\det\big(g_0^{-1}\Phi(X)\big)=a^2,\qquad a>0.
$$
If the current volume ratio is $a_0$, the nearby target metric $(a/a_0)^{2/n}\Phi(X)$ has exactly the desired ratio. This reduces a local problem to the Euclidean theorem. The research question is how much dimension one can save by solving just the scalar equation. In equal dimensions global volume constraints can intervene.

## 4. Prescribed membrane strain

For a reference metric $g_0$ and strain tensor $E$, solve
$$
\tfrac12(\Phi(X)-g_0)=E.
$$
The reduction to $\Phi(X)=g_0+2E$ is exact. On a surface the present threshold starts at $q=4$. For a curved target the corresponding next step is a nonlinear local correction using the verified infinitesimal inverse and estimates for the metric-dependent terms. A practical test is to support a small strain increment in an interior patch and keep the exterior fixed. The local solver in [Localized](../../results/de-leo-smooth-openness/lean/Gromov/Localized.lean) controls support. This leaves equilibrium, bending energy, injectivity, and the physically common $q=3$ case as separate issues.

## 5. Horizontal immersions

For an ambient distribution defined by one-forms $\alpha^a$, solve $X^*\alpha^a=0$. The variation in the direction $V$ is
$$
d(\alpha^a_X(V)) + d\alpha^a_X(V,dX).
$$
Test whether successive brackets recover missing directions when the algebraic term has a kernel. The relevant comparison is with [Bhowmick and Datta on horizontal immersions](https://arxiv.org/abs/2007.02058) and [del Pino and Shin on horizontal curves](https://arxiv.org/abs/2009.14518). Any extension needs to respect the conditions $X^*d\alpha^a=0$.

## 6. Pullback of a symmetric cubic tensor

A simple system is $\sum_a(dX^a)^{\otimes 3}=T$. Its linearization is $3\sum_a\operatorname{Sym}((dX^a)^{\otimes2}\otimes dV^a)$, using averaged symmetrization. Its adjoint involves $\partial_k(E^{ijk}\partial_iX^a\partial_jX^a)$. The first test is whether any nonzero symmetric cubic density still gives sufficiently many independent high-order map variations after the two contractions. Counting $\binom{n+2}{3}$ slots alone proves no sufficiency result.

The common feature is a local differential constraint with room to vary the map. The arguments give no fluid evolution estimates or field equations for the gravity hypothesis.
