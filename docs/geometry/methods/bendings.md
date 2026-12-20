# Which velocities come from isometric deformations?

[Lean import](../../../methods/lean/gromov/bendings.lean) · [Local definitions](../../../methods/lean/gromov/bendings/statement.lean) · [Nonlinear theorem](../../../methods/lean/gromov/bendings/conclusion.lean) · [Audit](../../../methods/lean/gromov/bendings/audit.lean)

Let $s=n(n+1)/2$, $\Phi(X)=(dX)^\top dX$, and $L_X V=(dX)^\top dV+(dV)^\top dX$. A bending on an open set $O$ is a smooth vector field along $X$ there with $L_X V=0$. Take $n>0$ and a nonempty Hausdorff second-countable smooth $n$-manifold $M$ without boundary. The target in the table is Euclidean.

| Dimension | What holds for a generic immersion $X$ | Lean |
| --- | --- | --- |
| $q<s$ | On every connected open set, the bendings are exactly $V=AX+b$ with $A^\top=-A$. Both coefficients are unique. Every smooth realization of the same metric is a single Euclidean motion of $X$ there. | [`strong76` and `unique_motion`](../../../methods/lean/gromov/bendings/below.lean) |
| $q>s$ | Any bending defined on $O$ can be realized near a prescribed compact $K\subset O$ as the initial velocity of an actual isometric path on $M$. The path fixes the exterior of a compact subset of $O$. | [`Paths.local_paths`](../../../methods/lean/gromov/bendings/conclusion.lean) |
| $q>s$ | For compact families of smooth velocities supported in a common compact set, membership in $\ker L_X$ is equivalent to realization by such paths with a common time interval. | [`Paths.generic`](../../../methods/lean/gromov/bendings/manifold.lean) and [`Paths.iff_path`](../../../methods/lean/gromov/bendings/necessary.lean) |

Below the threshold genericity is relative to immersions. Above it the good class is open and dense even in all smooth maps and consists of immersions. The [Whitney windows](../../../results/gromov-77-microflexibility/lean/gromov/targets.lean) test a single finite derivative order on locally finite compact chart sets, with a separate tolerance on each. All comparisons use the same source parametrization. For $q<s$ the immersion space must be nonempty for the result to give examples. [`Examples.inclusion`](../../../methods/lean/gromov/bendings/examples.lean) supplies one for $\mathbb R^n$ whenever $n\le q$. The file also proves existence on both sides at $3\to5$ and $3\to7$.

## How this uses items 76 and 77

[Gromov lists the two questions together on page 69](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=69). Here 77 means the microflexibility conjecture. The subsequent question about global uniqueness has the same number.

The existing [Cartan theorem](../../../results/gromov-76-cartan-rigidity/lean/gromov/rigidity/manifold.lean) and [parametric theorem](../../../results/gromov-77-microflexibility/lean/gromov/lifting/conclusion.lean) supply the initial generic classes. [`cartan` and `microflexibility`](../../../methods/lean/gromov/bendings/threshold.lean) project the strengthened results back to the original propositions `Rigidity.Cartan76` and `Targets.Microflexibility`. The latter expresses the first sentence of 77. The finite jet orders work for the whole family, and each chart has a common smooth rule linear in the tensor jet. [`strong77`](../../../methods/lean/gromov/bendings/above.lean) also retains [short lifting](../../../results/gromov-77-microflexibility/lean/gromov/lifting/statement.lean) for regular sections with common open representatives. Whether every continuous family in an abstract space of germs admits such representatives is outside this formalization.

**Related claim.** [Hanyu Liu's December 2 preprint](https://hexagonmath.org/2612.00183v1) claims generic uniqueness up to rigid motion for maps on a connected source below the threshold. This is relevant prior work for item 76. The Lean proof here uses the project's existing paired-jet result. The preprint has not been independently checked in this audit.

**Rigidity.** Cut off $V$ near one point to get a smooth compactly supported field $Z$. Openness keeps $X-tZ$ in the rigid class for some $t\ne0$. [Polarization](../../../methods/lean/gromov/bendings/local_result.lean) gives $\Phi(X+tZ)=\Phi(X-tZ)$ on the smaller open set where $Z=V$. Write the resulting congruence as
$$
X+tV=B(X-tV)+c,\qquad B^\top B=I.
$$
[Local affine spanning](../../../methods/lean/gromov/unification/span.lean) makes $I+B$ invertible. A row annihilating $I+B$ would make its product with $(B-I)X$ constant there, forcing that row to be zero. Thus
$$
A=t^{-1}(I+B)^{-1}(B-I),\qquad b=t^{-1}(I+B)^{-1}c.
$$
[The Cayley identity](../../../methods/lean/gromov/bendings/cayley.lean) gives $A^\top=-A$. This uses a single congruence. Local affine spanning also gives uniqueness on overlaps, so the coefficients propagate across the whole connected open set.

**Extension.** A cutoff can destroy the linearized equation in the transition region. For any approximate field $B$ and prescribed tensor $g$, [`Ambient.repair`](../../../methods/lean/gromov/bendings/repair.lean) uses the simultaneous differential inverse $R_X$ to form
$$
Z=B-R_X(L_X B-g).
$$
The correction vanishes wherever the residual vanishes on a neighborhood, since all its input jets vanish there. [`Ambient.splice`](../../../methods/lean/gromov/bendings/splice.lean) can therefore join a local solution and a global solution of the same inhomogeneous equation. In the homogeneous Euclidean problem take the exterior field to be zero.

## From the kernel to a nonlinear metric equation

[`Paths.solve`](../../../methods/lean/gromov/bendings/manifold.lean) allows $X_p$ to vary with $p$ in a compact parameter space. Choose compact $K\subset\operatorname{int}D$ and smooth families $V_p,H_p$ supported in $K$, with $H_p$ a symmetric covariant two-tensor. All spatial derivatives must vary jointly continuously. On a common interval $0\le t\le\epsilon$ there are regular immersions $Y_{t,p}$ with
$$
\Phi(Y_{t,p})=\Phi(X_p)+tL_{X_p}V_p+t^2H_p,\qquad
Y_{t,p}=X_p+tV_p+O(t^{3/2}).
$$
The metric equality is exact. The maps equal $X_p$ off $D$. For each spatial order and compact chart set the remainder bound is uniform in $p$. Hence the [right difference quotients](../../../methods/lean/gromov/bendings/velocity.lean) converge to $V_p$ in every spatial order there. Time differentiability away from zero is outside the statement.

1. The trial map $X+tV$ leaves the tensor $t^2(H-\Phi(V))$ to add. Split this tensor using a partition of unity. Only finitely many chart supports meet $K$.
2. On each chart, use the [local estimate](../../../results/gromov-77-microflexibility/lean/gromov/lifting/local_result.lean) with the **current** map as background. The exact increment is $t^2\rho_i(H-\Phi(V))$. Its order in time stays quadratic at each step. [The estimate](../../../methods/lean/gromov/bendings/increment.lean) converts a bound of size $z^4$ to one of size $C_j z^3$ for the correction. Take $z=B\sqrt{t}$.
3. [Transport the estimates](../../../methods/lean/gromov/bendings/remainder.lean) through chart changes and [sum the corrections](../../../methods/lean/gromov/bendings/assembly.lean). The finite sum is still $O(t^{3/2})$. Local finiteness and compactness keep the open jet tests valid for one common short time.
4. Taking $L_XV=H=0$ gives isometries. Conversely put $Q_t=(Y_t-X)/t$. Isometry gives $L_XQ_t+t\Phi(Q_t)=0$ for $t>0$. [`Paths.necessary`](../../../methods/lean/gromov/bendings/necessary.lean) passes to the limit using convergence of the first spatial derivatives. It applies without genericity.

For a local input, [`Paths.realize`](../../../methods/lean/gromov/bendings/conclusion.lean) first extends the velocity and then integrates it. The neighborhood of agreement and the compact support bound are chosen before the local velocity.

## How item 42 enters

[Item 42](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=42) allows a general pseudo-Riemannian target. The [first variation](../../../methods/lean/gromov/bendings/variation.lean) includes the derivative of the ambient metric and respects changes of source and target charts. [`Ambient.of_case42`](../../../methods/lean/gromov/bendings/splice.lean) gives linearized gluing at every dimension pair with a proof of `Case42 n q`. [`Ambient.known_range`](../../../methods/lean/gromov/bendings/splice.lean) instantiates the [proved range](../../../results/gromov-42-curved-targets/lean/gromov/curved/graded_three.lean) $q>s$ and either $n\le3$ or $q\ge s+n-2$. A nonlinear path theorem for arbitrary curved targets would still require an appropriate local nonlinear estimate.

For a connected nontrivial $M$ admitting an immersion, $q>0$ and $q\ne s$, [`Paths.criterion`](../../../methods/lean/gromov/bendings/conclusion.lean) says that generic local realization of velocities is equivalent to $q>s$. The [obstruction below the threshold](../../../methods/lean/gromov/bendings/threshold.lean) uses two points. A rigid velocity satisfies $(X(p)-X(a))\cdot(V(p)-V(a))=0$. Extension of every local translation near $p$ while freezing $a$ would force $X(p)=X(a)$ and then $V(p)=V(a)$, a contradiction. [`Paths.compare`](../../../methods/lean/gromov/bendings/conclusion.lean) relates this criterion to `Case42` in the range of [`sharp42`](../../../methods/lean/gromov/unification/ambient.lean) by comparing the dimension conditions. It does not derive the missing curved cases. The nonlinear criterion at $q=s$ remains undecided here.

In four source dimensions $s=10$. The Euclidean results give rigidity for $4\le q\le9$ on $\mathbb R^4$ and local realization of velocities from $q=11$ onward. For $4\to11$ the Euclidean path theorem already applies. The [formal displacement theorem](../../../results/gromov-42-curved-targets/lean/gromov/curved/slice/range.lean) now supplies `Case42 4 11`, the remaining dimension hypothesis of the curved-target gluing theorem at this pair.

## Reproduce

From the bootstrapped `math` directory run

```sh
lake env lean --root=results/gromov-77-microflexibility/lean -DwarningAsError=true results/gromov-77-microflexibility/lean/statement_audit.lean
./verify.sh bendings
```

The first command checks the background definitions against independent predicates. The second prints the definitions in [the audit](../../../methods/lean/gromov/bendings/audit.lean), checks the two original propositions by type, and exports the selected theorems with their dependencies for kernel replay. On December 14, 2026, the 43 queried theorems each reported only `propext`, `Classical.choice` and `Quot.sound`. The default Lean kernel, paranoid Lean kernel, con-leche and con-ron all accepted the export of 65,570 declarations including dependencies. The formal results are relative to the displayed definitions. They do not establish priority.
