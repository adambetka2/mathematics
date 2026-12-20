# Which geometric questions actually follow?

[Results and verification](extensions.md) · [A common dimension law](../../results/gromov-77-multiplicity/README.md) · [Original questions, pp. 69–70](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=69)

**Research screen, 14 December 2026.** We found no named open conjecture that simultaneously lacks a public proof claim, lacks a public Lean solution and follows immediately from our results. Our proposed targets, equal-metric tuples and global embedding, require further arguments. The direct implications below have Lean proofs here. No priority claim is attached to them.

## What follows

| Result | Scope of the deduction |
| --- | --- |
| [Uniqueness versus arbitrarily many independent parameters](../../results/gromov-77-multiplicity/lean/gromov/freedom/multiplicity.lean) | In the smooth Euclidean fibre through a generic immersion on a connected nontrivial source, below $s=n(n+1)/2$ there is exactly one ambient congruence class. Above $s$ every nonempty proper open region admits continuous families indexed by $[0,1]^l$ for every finite $l$, with pairwise distinct classes. The generic comparison assumes an immersion exists. |
| [Exact growth of derivatives of localized bendings](../../results/gromov-77-multiplicity/lean/gromov/freedom/density.lean) | Any simultaneous differential inverse gives a limiting dimension of $q-s$ per derivative index. This holds for curved targets wherever item 42 has been established. |
| [Bendings and realized velocities have identical finite spans](../../results/gromov-77-multiplicity/lean/gromov/freedom/paths.lean) | Above $s$ on the regular Euclidean class the same derivative count holds for actual isometric paths. Below $s$, [both spaces vanish](../../results/gromov-77-multiplicity/lean/gromov/freedom/threshold.lean) on proper closed supports on a generic connected immersion. |

The survey prints **77 twice**. The first is the microflexibility conjecture. The second asks for conditions governing global uniqueness or multiplicity. The first row answers a generic smooth part of the second question. Congruence fixes the source parametrization. The problem of an arbitrary prescribed metric and the analytic category are separate. At $q=s$ the finite differential inverse is impossible in Euclidean space, but this alone says nothing decisive about the number of realizations.

## Why some apparent corollaries fail the screen

* **Cartan rigidity, item 76.** [Hanyu Liu](https://hexagonmath.org/2612.00183v1) claims global rigidity for generic smooth maps in the strict lower range. Compare the quantifier over maps with our [relative immersion statement](../../results/gromov-76-cartan-rigidity/lean/gromov/rigidity/statement.lean) and [local to global argument](../../methods/lean/gromov/unification/continuation.lean). A published claim alone suffices to exclude a problem from an unclaimed list.
* **Item 42 for every smooth ambient metric.** Writing $r=q-s$, our [exact reduction](../../methods/lean/gromov/unification/background.lean#L63) leaves $n\ge10$, $1\le r\le\lfloor(n-6)/3\rfloor$ with $n\ge4r+4$ or $n\ge3(r+3)$, for metrics outside the [chart criterion](../geometry/curved/background.md). [Necessary obstructions](../geometry/curved/coisotropic.md) constrain a failure. The [sharp barrier](../../results/gromov-42-curved-targets/lean/gromov/curved/pencil/maximum.lean) rules out extending one test by increasing its parameter dimension.
* **Equal-metric tuples, item 78.** [Gromov](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=69) asks about approximating *every* tuple of continuous maps by a tuple inducing one common metric. He records ranges for $C^1$ maps and analytic pairs. Taking many points in one local family produces tuples near a diagonal. It provides no approximation to an arbitrary tuple whose entries can start far apart.
* **Items 79 and 81.** The [regularity questions](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=70) include low-regularity Alexandrov input and analytic realization. Smooth estimates with derivative loss give neither the endpoint bounds nor the analytic continuation required.
* **Two surface problems.** The public `openai/math` catalogue lists a [closed-surface immersion into four-space](https://github.com/openai/math/blob/main/lean/docs/333.md) and a [smooth obstruction to local immersion into three-space](https://github.com/openai/math/blob/main/lean/docs/334.md). Both have explicit proof claims and Lean entries. They concern prescribed metrics. A generic theorem in map space would not imply either assertion.

The screen used Gromov's survey, indexed papers and preprints including arXiv and Hexagon, and public Lean and GitHub searches. The [public catalogue snapshot](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/CONTENTS.md) was searched alongside the formalization index. The recursive file listing was truncated. A statement in a challenge file alone is insufficient evidence of a proof. This screen did not independently verify the external preprints or replay their proofs. No search can certify worldwide absence of prior work.

## One larger target to keep in view

**Global smooth isometric embedding with one extra coordinate.** For every closed smooth Riemannian $n$-manifold with $n\ge3$, does a smooth embedding into $\mathbb R^{s+1}$ induce its given metric? No parallelizability assumption. No genericity assumption on the metric. The number $s+1$ comes from the proved differential-inversion threshold. There is no assertion here that this dimension is optimal for embedding.

The following claims by Yang and Wang narrow the target considerably.

* [All smooth parallelizable manifolds, $n\ge3$](https://hexagonmath.org/2610.00690v1) at $s+1$.
* [All closed manifolds](https://hexagonmath.org/2611.00153v1) at $s+28$.
* [Local smooth realization, $n\ge5$](https://hexagonmath.org/2610.00378v4) at $s$.
* [Global smooth realization, $n\ge2^{256}$](https://hexagonmath.org/2612.01106v1) at $s$.

We found no general solution in this review. The project would need both a way of reaching an arbitrary prescribed metric and a way of controlling self-intersections. Openness of the image near a regular map supplies neither. A concrete obstruction to a naive path argument is loss of regularity of the map jets along continuation, which can collapse the allowed step sizes. Compactness of the path of metrics does not imply compactness of any of its lifts.

A possible first test for that program is to bound the correction cost along a family of approximate realizations relative to its metric error and its embedding stability margin. Such a bound would have to survive changes of scale and chart without assuming a global frame. No such estimate or embedding theorem is claimed here. The scale of a prize cannot be assigned objectively to a problem.
