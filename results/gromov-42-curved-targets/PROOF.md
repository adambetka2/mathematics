# The linearized metric operator with a curved target

[Gromov, item 42, pp. 41–42](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=42) asks whether, for $q>s_n=n(n+1)/2$ and every smooth target metric $h$, the linearization of $X\mapsto X^*h$ has a differential right inverse on generic maps $M^n\to N^q$.

Statement. Let $n\ge1$ and $q>s_n$. Let $M^n$ and $N^q$ be nonempty, Hausdorff, second-countable smooth manifolds and $h$ a smooth symmetric nondegenerate $2$-tensor on $N$ of any signature. Put $\Phi_h(X)=X^*h$. Case $(n,q)$ of item 42 asks for a set $\mathcal U$ of smooth maps $M\to N$, open and dense in the strong Whitney topology, orders $a,b$, and in each pair of charts a smooth rule $r$ on an open set of $a$-jets of maps, linear in $b$-jets of symmetric tensors, such that for every $X\in\mathcal U$ and every smooth symmetric $2$-tensor $g$ on $M$ the field $V=r(x,j^aX)(j^bg)$ transforms as a tangent vector along $X$ in all target charts and
$$
d\Phi_h(X)[V]=g .
$$
(`Conjecture42`, `Case42`, `Generic`, `Inverts`)

**Result.** Write $r=q-s_n\ge1$.

1. Case $(n,q)$ holds for every smooth nondegenerate $h$ whenever $n\le9$, or $n\le3r+5$, or $n\le4r+3$ and $n\le3r+8$. This contains $n=1$, $q\ge2$; $n=2$, $q\ge4$; and $q\ge s_n+n+\lfloor(n-2)/2\rfloor$. (`Conormal.Reorder.range42`, `Curve.manifold`, `Surface.manifold`, `Minor.sharp_manifold`)
2. Item 42 in full is equivalent to the cases with $n\ge10$, $1\le r\le\lfloor(n-6)/3\rfloor$, and $n\ge4r+4$ or $n\ge3r+9$. (`Conormal.Reorder.reduced42`)
3. For special targets every $n\ge1$ and $q>s_n$ holds:
   * $N$ covered by charts in which $h$ agrees near each point with a metric from a family whose connection jets generate no infinite algebraically independent sequence (`Conormal.Background.manifold`). On $\mathbb R^q$ it suffices that the coefficients of $h$ lie in a finitely generated algebra of smooth functions closed under coordinate derivatives, for example $h=(2+\sin y_j)I$ (`Conormal.Background.finite_metric`, `Conormal.Background.Periodic.generic`).
   * $N$ compact and $h$ analytic at each point in some chart of the atlas (`Conormal.Analytic.compact_target`).
   * $N=\mathbb R^q$ with polynomial connection coefficients, for example $h=e^{y_j}I$ (`Poly.manifold`, `Exponential.example_metric`).
   * $N=\mathbb R^q$ with a scalar gauge, for example the round metric of the open upper hemisphere in its central chart (`projective`, `Round.hemisphere`).

The orders $a,b$ are shown to exist; no numerical bound is given except in the explicit formulas of Steps 3–5. Further pairs, including $10\to56$, are treated in [smooth targets](../gromov-42-smooth-targets/). Detailed notes for every step are in [the curved target notes](../../docs/geometry/curved/overview.md).

## Proof

**Step 1. The linearization.** With $U_i=\partial_iX$ and $W=h(X)V$,
$$
d\Phi_h(X)[V]_{ij}=U_i\cdot\partial_jW+U_j\cdot\partial_iW-K_h(X)(U_i,U_j,V),
$$
where $K_h(u,v,w)=(D_uh)(v,w)+(D_vh)(u,w)-(D_wh)(u,v)$. Index raising is smooth by nondegeneracy, so it suffices to produce $W$. With $H_{ij}=\partial_i\partial_jX+\Gamma(X)(U_i,U_j)$ this reads
$$
d\Phi_h(X)[V]_{ij}=\partial_i(U_j\cdot W)+\partial_j(U_i\cdot W)-2H_{ij}\cdot W .
$$
(`first_variation`, `normal_form`, `Metric.raise`, `Minor.identity`)

**Step 2. From charts to manifolds.** It suffices to give, for one order $k$ and every smooth nondegenerate metric $m$ on $\mathbb R^q$, a coordinate solver: an open test on $k$-jets of maps $\mathbb R^n\to\mathbb R^q$, a smooth rule linear in jets of $g$ that solves the linearized equation wherever the test holds, and finite perturbation families whose dense parameters satisfy the test everywhere on any open domain. Each metric germ is extended to a metric on all of $\mathbb R^q$ by a bump function. Strong Whitney openness and density are handled on locally finite covers by compact chart pieces, with compactly supported perturbations and a locally stationary limit. Partitions of unity on source and target are applied to the input tensor before solving, and the outputs are transformed to a common chart as tangent vectors. (`Atlas.Coordinate`, `Atlas.local_to_global`, `Atlas.of_book`, `Atlas.generic`, `Atlas.inverts`)

**Step 3. Curves.** For $n=1$ write $u=X'$, $a=u'$ and $w=a+\Gamma_X(u,u)$. Then $\tfrac12d\Phi_h(X)[V]=(u\cdot W)'-w\cdot W$. Taking $W=(fQ)'+fA$ gives $2f$ as soon as
$$
u\cdot Q=0,\qquad u\cdot A=(w+a)\cdot Q,\qquad w'\cdot Q-w\cdot A=1 .
$$
For each pair $(i,j)$ two explicit candidates produce $F=w\cdot Z$ and $H=u_iw'\cdot Z-w_i(w+a)\cdot Z$ with $Z=u_ie_j-u_je_i$; weighting by these values and dividing by $\sum(F^2+H^2)$ solves the system wherever this sum is nonzero. The bad jets lie on regular zero loci of two functions, so generic curves avoid them on the whole line. The rule uses four derivatives of $X$ and one of $g$. (`Curve.solve`, `Curve.inverse`, `Curve.regular_cover`, `Curve.avoid`, `Curve.patch_solver`, `Curve.manifold`)

**Step 4. The free range $q\ge s_n+2n$.** Let $Z$ have the $n+s_n$ columns $U_i$ and $H_{ij}$, $i\le j$. Where they are independent, solve $Z^{\mathsf T}W=(0,-g/2)$ with the Gram matrix $Z^{\mathsf T}Z$, which is positive definite in coordinates even for indefinite $h$. Step 1 gives $d\Phi_h(X)[V]=g$. A dependence $Zb=0$ normalized by one coefficient is cut out by $q+1$ independent equations against $n+(n+s_n)$ extra variables, so generic maps avoid it. (`FreeMap.solve_spec`, `FreeMap.identity`, `FreeMap.independent_dense`, `FreeMap.manifold`)

**Step 5. Differentiated minors.** Replace column $i$ of $Z$ by a coordinate vector to get $T$, and let $f_{ir}=\det(Z^{\mathsf T}T)$. Appending gradient rows of the $f_{ir}$ to $Z$ and correcting $W$ by adjugate terms gives an exact inverse where the enlarged frame has independent columns. Counting independent equations at a failure gives generic avoidance for $q\ge s_n+n+\lfloor n/2\rfloor$, then $\lfloor(n-1)/2\rfloor$, then $\lfloor(n-2)/2\rfloor$. (`Minor.cancellation`, `Minor.correct`, `Minor.manifold`, `Minor.improved_manifold`, `Minor.sharp_manifold`, `Minor.three_nine`)

**Step 6. Surfaces in four dimensions.** For $n=2$, $q=4$, write the system in the basis $(U_0,U_1,e_r,e_s)$. Second derivatives of $X$ move single entries of the coefficient rows without changing the frame. An obstruction in the differential algebra of the adjoint equations shows that bad jets are covered by finitely many regular pieces. For $q\ge5$ Step 5 applies. (`Surface.finite_cover`, `Surface.certificate`, `Surface.ChartRing.solver`, `Surface.four`, `Surface.manifold`)

**Step 7. The multiplier ideal.** For general metrics, work in the polynomial ring of map jets and connection jets, with the universal ideal $I(n,q)$ of multipliers that clear the density values of the formal adjoint. If every prime containing $I(n,q)$ carries $n+1$ independent conditions on map jets, finitely many tests suffice, a uniform coordinate solver exists, and Step 2 gives the case. (`Conormal.Ambient.finite_of`, `Conormal.of_tests`, `Conormal.manifold`)

**Step 8. Excluding bad primes.** A prime that fails the tests has a bounded number of independent map conditions. It is then displaced or persistent. Successive arguments exclude both alternatives in growing ranges of $(n,r)$: slices, quadratic and pencil relations, projective ratios, adaptive rows, overlapping rows, layers and reordering. The last range is the one in the Result. $\qquad\blacksquare$ (`Conormal.Slice.displaced`, `Conormal.Coisotropic.persistent`, `Conormal.Slice.range42`, `Conormal.Quadratic.range42`, `Conormal.Pencil.range42`, `Conormal.Mixed.range42`, `Conormal.Many.range42`, `Conormal.Overlap.range42`, `Conormal.Layer.range42`, `Conormal.Reorder.no_persistent`, `Conormal.Reorder.no_moving`, `Conormal.Reorder.range42`, `Conormal.Reorder.reduced42`)

**Step 9. Special targets.** If the metric germs come from a family whose connection jets generate a finite algebra, the tests of Step 7 are uniform over the family. (`Conormal.Background.from_tests`, `Conormal.Background.manifold`) For a compact target with analytic charts, each point has an analytic patch of finite order and compactness gives a common order. (`Conormal.Analytic.finite_order`, `Conormal.Analytic.compact_target`) For polynomial connection coefficients the multiplier ideal contains a nonzero polynomial, and certificates give a generic inverse. (`Poly.seed`, `Poly.local_inverse`, `Poly.generic_inverse`, `Poly.manifold`) If $hT=\rho I$ with $K_h(u,v,Tw)=(D_u\rho)\,(v\cdot w)+(D_v\rho)\,(u\cdot w)$, then $R^h_Xg=T(X)R^0_X(g/\rho(X))$ with the Euclidean inverse $R^0$. For the hemisphere $D=1+y\cdot y$, $\rho=D^{-1}$, $T=I+yy^{\mathsf T}$. (`projective`, `Round.metric`, `Round.hemisphere`)

## Limits of the methods

* The scalar gauge fails for $h=(1+y_1+y_1^2)I$ and for $h=e^{y_1}I$ at $n=2$, $q=4$. (`Conformal.at_threshold`, `Exponential.four`)
* If $q<n+s_n$, every replacement determinant of Step 5 vanishes identically, and at a double dependence every first variation vanishes, so that test cannot repair the rank. (`Minor.narrow_fails`, `Minor.double_fails`)
* At $dX=0$, every multiplier of Step 9 vanishes for all higher jets, so specialization cannot be commuted with the construction. (`Poly.degeneracy`)
* `Round.hemisphere` is stated for the explicit metric on $\mathbb R^q$, not for maps crossing the boundary of the hemisphere.

## Lean

The library has 590 files under [lean/Gromov/Curved](lean/Gromov/Curved/). The main ones:

| File | Content |
|---|---|
| [Statement.lean](lean/Gromov/Curved/Statement.lean) | Item 42 for curved targets |
| [Audit.lean](lean/Gromov/Curved/Audit.lean) | Axiom reports for all roots |
| [Variation.lean](lean/Gromov/Curved/Variation.lean) | The linearization formula |
| [Dual.lean](lean/Gromov/Curved/Dual.lean) | Index raising and Christoffel symbols |
| [AtlasReduction.lean](lean/Gromov/Curved/AtlasReduction.lean) | Coordinate solvers give the manifold statement |
| [AtlasInverse.lean](lean/Gromov/Curved/AtlasInverse.lean) | Assembly of the inverse across charts |
| [CurveAlgebra.lean](lean/Gromov/Curved/CurveAlgebra.lean) | The curve identities |
| [CurveManifold.lean](lean/Gromov/Curved/CurveManifold.lean) | Curves in every target |
| [FreeIdentity.lean](lean/Gromov/Curved/FreeIdentity.lean) | The free-map identity |
| [FreeManifold.lean](lean/Gromov/Curved/FreeManifold.lean) | The range $q\ge s_n+2n$ |
| [MinorIdentity.lean](lean/Gromov/Curved/MinorIdentity.lean) | The lowered equation with $H_{ij}$ |
| [MinorCancel.lean](lean/Gromov/Curved/MinorCancel.lean) | Cancellation of the minor correction |
| [MinorManifold.lean](lean/Gromov/Curved/MinorManifold.lean) | The range $q\ge s_n+n+\lfloor n/2\rfloor$ |
| [MinorImproved.lean](lean/Gromov/Curved/MinorImproved.lean) | The range $q\ge s_n+n+\lfloor(n-1)/2\rfloor$ |
| [MinorSharp.lean](lean/Gromov/Curved/MinorSharp.lean) | The range $q\ge s_n+n+\lfloor(n-2)/2\rfloor$ |
| [MinorLimits.lean](lean/Gromov/Curved/MinorLimits.lean) | Where the minor test stops |
| [SurfaceSolver.lean](lean/Gromov/Curved/SurfaceSolver.lean) | The local solver for surfaces in four dimensions |
| [SurfaceManifold.lean](lean/Gromov/Curved/SurfaceManifold.lean) | Surfaces, and the combined range of Steps 3–6 |
| [ConormalCodimension.lean](lean/Gromov/Curved/ConormalCodimension.lean) | Finitely many tests from tests at every prime |
| [UniformSolver.lean](lean/Gromov/Curved/UniformSolver.lean) | A coordinate solver from finitely many tests |
| [UniformManifold.lean](lean/Gromov/Curved/UniformManifold.lean) | The range $q\ge s_n+n-1$ |
| [GradedThree.lean](lean/Gromov/Curved/GradedThree.lean) | The range $q\ge s_n+n-2$ |
| [Reorder/Range.lean](lean/Gromov/Curved/Reorder/Range.lean) | The final range and the reduction of item 42 |
| [Reorder/Exclude.lean](lean/Gromov/Curved/Reorder/Exclude.lean) | Exclusion of persistent and moving primes |
| [Background/Manifold.lean](lean/Gromov/Curved/Background/Manifold.lean) | Targets with a finite chart algebra |
| [Background/Metric.lean](lean/Gromov/Curved/Background/Metric.lean) | Finitely generated coefficient algebras on $\mathbb R^q$ |
| [Background/Periodic.lean](lean/Gromov/Curved/Background/Periodic.lean) | The example $(2+\sin y_j)I$ |
| [Analytic/Manifold.lean](lean/Gromov/Curved/Analytic/Manifold.lean) | Compact targets with analytic charts |
| [Manifold.lean](lean/Gromov/Curved/Manifold.lean) | Polynomial connection coefficients |
| [Exponential.lean](lean/Gromov/Curved/Exponential.lean) | The example $e^{y_j}I$ |
| [Projective.lean](lean/Gromov/Curved/Projective.lean) | Targets with a scalar gauge |
| [Hemisphere.lean](lean/Gromov/Curved/Hemisphere.lean) | The hemisphere gauge |
| [Sphere.lean](lean/Gromov/Curved/Sphere.lean) | The central chart of the hemisphere |
| [Obstruction.lean](lean/Gromov/Curved/Obstruction.lean) | Failure of the scalar gauge |
| [Degenerate.lean](lean/Gromov/Curved/Degenerate.lean) | Vanishing of multipliers at $dX=0$ |

The subfolders hold the exclusion arguments of Step 8 and Step 9: [Slice](lean/Gromov/Curved/Slice/), [Quadratic](lean/Gromov/Curved/Quadratic/), [Pencil](lean/Gromov/Curved/Pencil/), [Mixed](lean/Gromov/Curved/Mixed/), [Many](lean/Gromov/Curved/Many/), [Overlap](lean/Gromov/Curved/Overlap/), [Layer](lean/Gromov/Curved/Layer/), [Reorder](lean/Gromov/Curved/Reorder/), [Coisotropic](lean/Gromov/Curved/Coisotropic/), [SymbolPair](lean/Gromov/Curved/SymbolPair/), [Coupled](lean/Gromov/Curved/Coupled/), [Torsion](lean/Gromov/Curved/Torsion/), [Orbit](lean/Gromov/Curved/Orbit/), [Degeneration](lean/Gromov/Curved/Degeneration/), [Dilation](lean/Gromov/Curved/Dilation/), [Syzygy](lean/Gromov/Curved/Syzygy/), [Extension](lean/Gromov/Curved/Extension/), [Convergence](lean/Gromov/Curved/Convergence/), [Region](lean/Gromov/Curved/Region/), [Background](lean/Gromov/Curved/Background/) and [Analytic](lean/Gromov/Curved/Analytic/).
