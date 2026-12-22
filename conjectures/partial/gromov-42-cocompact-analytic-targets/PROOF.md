# Generic infinitesimal inversion for cocompact analytic targets

[Gromov's item 42](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=42) asks whether the linearized metric operator is generically infinitesimally invertible when $q>n(n+1)/2$. The [compact analytic case](../gromov-42-curved-targets/) is proved in this repository. Here compactness of the target is replaced by cocompactness under isometries.

**Theorem.** Let $M^n$ and $N^q$ be nonempty Hausdorff second-countable smooth manifolds with $n>0$ and $q>n(n+1)/2$. Let $h$ be a smooth nondegenerate symmetric tensor on $N$ of any signature such that

* every point of $N$ lies in a chart in which the matrix of $h$ is real analytic at that point, and
* there is a compact $K\subset N$ such that every point of $N$ is carried into $K$ by an analytic diffeomorphism of $N$ preserving $h$.

Then there is a set $\mathcal U$ of smooth maps $M\to N$, open and dense in the strong Whitney topology, together with orders $a,b$, open sets $\Omega_{c,d}$ of $a$-jets and smooth rules $r_{c,d}$, one for each pair of charts, such that for every $f\in\mathcal U$ the $a$-jets of $f$ lie in $\Omega$ and for every smooth symmetric two-tensor $g$ on $M$ there is a vector field $V$ along $f$ with
```math
\frac{d}{dt}\Big|_{t=0}(f+tV)^*h=g,\qquad V(x)=r_{c,d}\big(x,j^a_xf\big)\big(j^b_xg\big)
```
in every pair of charts. $\qquad$(`arbitrary_atlas`)

On the same kind of set the metric pullback $f\mapsto f^*h$ is also locally open and has short parametric lifts. (`arbitrary_openness`) Both statements hold with smooth isometries in place of analytic ones. (`smooth_action`, `smooth_openness`) Neither manifold needs to be compact, and no freeness, properness or discreteness of the isometric action is used. The case of general smooth metrics without local analyticity is not covered.

## Proof

**Step 1. Local solvers.** Every point $p\in N$ has a patch: an open set $W\ni p$ inside a chart $d$, a finite order $k$, and for each compact $L\subset W$ a solver of the linearized equation at order $k$ for maps into $d(L)$. This is the compact analytic theorem. (`patch_at`)

**Step 2. Finitely many patches.** Cover the compact set $K$ by finitely many patches and let $k$ be the largest of their orders. For $y\in N$ choose an isometry $f$ with $f(y)\in K$ and a patch $W\ni f(y)$ with chart $d$. Use the chart $d\circ f$ on $f^{-1}(W)$. Since $f$ preserves $h$, the coordinate matrix of the metric is unchanged. For compact $L\subset f^{-1}(W)$ the set $f(L)$ is compact and $d(f(L))$ is the required coordinate set, so the original solver works at the same order. Every point therefore has a patch of order at most $k$. (`translated_order`) The orders are then raised to one common value. (`of_bounded`)

**Step 3. Enlarging the atlas.** A chart in this formalization must belong to the given atlas. For a maximal analytic atlas the translated charts are already in it. (`covered`, `cocompact_target`) For an arbitrary atlas, adjoin all translated charts $d\circ f$. The enlarged atlas is smoothly compatible and contains the original one. (`bigger_manifold`, `subset`) A single metric on the enlarged atlas agrees with $h$ through an original chart, using the cocycle of chart changes and surjectivity of chart derivatives. (`align`, `metric`)

**Step 4. Generic set and inverse on the enlarged atlas.** The atlas theorem for bounded orders gives an open dense set $\mathcal U$ with a right inverse on the enlarged atlas. (`Atlas.of_book`)

**Step 5. Back to the original atlas.** Whitney openness and density pass back to the original atlas, because near each point only finitely many tests are active and continuity of the jet coordinate change gives one tolerance for them. A locally finite refinement assembles the tolerances. (`local_test`, `shrink`, `generic_small`) The inverse is restated in the original chart labels using equality of the metric germs. (`restrict_inverse`) $\qquad\blacksquare$ (`smooth_action`, `arbitrary_atlas`)

**Step 6. Openness and lifts.** The nonlinear theorem for curved targets turns a generic set with a right inverse into one on which the pullback is locally open and has short parametric lifts. (`curved_open_and_lifts_of_generic_inverts`, `arbitrary_openness`)

## Lean

| File | Content |
|---|---|
| [Statement.lean](lean/AnalyticTargets/Statement.lean) | Isometries in charts, cocompactness, and covering by atlas charts |
| [Transport.lean](lean/AnalyticTargets/Transport.lean) | Translated patches, and closure of a maximal analytic atlas under isometries |
| [Proof.lean](lean/AnalyticTargets/Proof.lean) | The theorem for a maximal analytic atlas |
| [Enlarge.lean](lean/AnalyticTargets/Enlarge.lean) | Smooth cocompactness and the atlas enlarged by translated charts |
| [Align.lean](lean/AnalyticTargets/Align.lean), [Metric.lean](lean/AnalyticTargets/Metric.lean) | A consistent metric on the enlarged atlas |
| [Uniform.lean](lean/AnalyticTargets/Uniform.lean) | One bound for the orders of all translated patches |
| [Window.lean](lean/AnalyticTargets/Window.lean), [Generic.lean](lean/AnalyticTargets/Generic.lean) | Transfer of Whitney openness and density to the original atlas |
| [Restrict.lean](lean/AnalyticTargets/Restrict.lean) | The inverse in the original chart labels |
| [Arbitrary.lean](lean/AnalyticTargets/Arbitrary.lean) | The theorems for an arbitrary atlas |
| [Audit.lean](lean/AnalyticTargets/Audit.lean) | The hypotheses and conclusions written out, with axiom reports |
