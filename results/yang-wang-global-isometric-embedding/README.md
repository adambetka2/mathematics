# 41. Yang–Wang, global smooth embedding in s+28

Source — [Yang–Wang, global smooth embedding in s+28](https://hexagonmath.org/2611.00153v1)

## Target from the shortlist

**Paper. Hard.** Track global errors against the correction radius and injectivity margin. See [the project comparison](../../docs/geometry/embedding/overview.md).

## Status

**Partial.** The [statement](lean/global_embedding/statement.lean) encodes Theorem 1.1 for every compact
Hausdorff smooth manifold without boundary. The pullback uses the Euclidean dot
product in coordinates. The embedding has a smooth map, injective tangent maps
and a homeomorphism onto its image. No global frame is assumed.

[Yang and Wang, Theorem 1.1](https://hexagonmath.org/pdf/2611.00153v1)
give a public manuscript for this bound. They identify the new range as
$n\ge 15$. Their [Lean development for parallelizable manifolds](https://github.com/yang-wc25/global-embedding-lean)
treats a different source class. Their [critical-dimension project](https://github.com/yang-wc25/global-isometric-embedding-lean)
described itself as a blueprint at review. I found no public Lean proof
of the full statement in those repositories or the checked OpenAI catalogue.

## Verified estimates

* [Margin](lean/global_embedding/margin.lean) uses the local retractions and partition estimates
  from [#28](../gromov-33-ambient-diffeomorphisms/lean/ambient_diffeomorphisms/estimate.lean). Given a smooth embedding
  $X$ and any $a,b>0$, one positive first-jet radius on finitely many compact
  chart pieces covering the source guarantees $\|Y-X\|_\infty\le a$ and
  $\|(Y-X)(x)-(Y-X)(y)\|\le b\|X(x)-X(y)\|$ for every pair. Indeed the
  displacement extends to an ambient function with derivative bounded by $b$.
  If $b<1$, every chord retains at least the fraction $1-b$. Norms in the
  estimates use the project's finite product norm.
* [Correction](lean/global_embedding/proof.lean) combines this radius with the project's
  [joint theorem](../de-leo-smooth-openness/lean/gromov/joint.lean). For $n>0$ and
  $q>s_n$, every embedded member of a single open dense regular set admits a
  finite metric jet order and a positive error tolerance for each requested
  pair $a,b$. Under that tolerance the exact solution stays within the safe
  first-jet radius. Starting at an arbitrary smooth embedding, regularizing
  and correcting use at most $2a$ displacement and retain at least
  $(1-b)^2$ of each original chord. The metric error is measured at the
  regularized center.
* [Global consequences](lean/global_embedding/global.lean) prove the full empty and zero-dimensional
  cases. In each positive dimension the project's Whitney construction supplies
  a starting embedding in $s_n+28$. Thus on every such nonempty closed source
  there is a nonempty open neighborhood of realizable metrics. The theorem
  `ratio` also handles varying centers and tolerances when the tested error
  divided by the tolerance tends to zero.
* [Uniformity](lean/global_embedding/family.lean) gives one finite chart family, derivative order
  and positive metric error threshold for an entire compact parameter space
  of regular embeddings, assuming the center maps vary continuously in
  $C^1$ and their metrics in $C^\infty$. A finite subcover and triangle
  estimates give the same displacement and chord guarantees everywhere.
  This asserts pointwise existence without a continuous choice of solutions.

The missing step is to reach an **arbitrary prescribed metric**. The tolerance
is existential and can shrink with the center. The preprint uses scaled
estimates over a high-frequency construction in Sections 6–7. Compactness
of the source alone does not establish compactness of such a family of
centers, or show that its errors beat the tolerances proved here.

## Check

```sh
lake build +global_embedding.family
lake env lean --root=results/yang-wang-global-isometric-embedding/lean -DwarningAsError=true results/yang-wang-global-isometric-embedding/lean/global_embedding/audit.lean
```
