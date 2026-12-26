# Smooth maps with the same pullback

[Gromov, item 78, p. 69](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=69) asks when tuples of continuous maps from all smooth $n$-manifolds to $\mathbb R^q$ admit approximation by $C^r$ maps inducing equal metrics. The question says maps. Its surrounding discussion and the Nash–Kuiper comparison also motivate asking for immersions. Distinguish the equal-pullback version in the existing definition `EqualMetric`, which allows a common degenerate tensor, from `C0ApproxEqualMetricImmOn` which requires injectivity of the differential.

## Statement

For $n,q\ge1$, $k\ge2$ and $1\le r\le\infty$, let $P$ assert that for every nonempty Hausdorff second-countable smooth boundaryless $n$-manifold, every $k$ continuous maps to $\mathbb R^q$, every compact subset and every $\epsilon>0$, there exist $k$ globally $C^r$ maps with identical pullbacks of the Euclidean quadratic form everywhere, within $\epsilon$ of the respective maps on the compact subset. Determine whether $P$ is equivalent to $q\ge n$. Include the existing smooth pair target without the immersion condition. A solution would decide the entire compact-open classification for equality of tensors in finite and smooth regularity. It would leave the positive definite variant in a separate category.

The source and this repository leave the main range between $n$ and $n(n+1)/2$ open for approximation. Literature and formalization searches for equal metrics and isotropic approximations, including citations of Gromov in OpenAlex and Semantic Scholar, did not identify this classification. LeanSearch was forbidden, the Reservoir API returned 404 and the DataCite query timed out. [Petrunin and Yashinski, sections 2 and 3 and historical notes](https://anton-petrunin.github.io/papers/pdp-maps/pdp-minimum.pdf) discuss Brehm extension and the Akopyan approximation theorem for piecewise distance-preserving maps. The piecewise approximation principle is prior work. Check whether it can be combined with a common smoothing that preserves metric equality.

## Approach

Approximate the tuple by a map into a fine cubical skeleton of dimension at most $n$. Build piecewise distance-preserving maps of the skeleton to $\mathbb R^q$ close to each of the desired projections after a common scaling. Start by sorting the distances of the coordinates to the grid. Move vertex values by small steps using a radial extension on the entire star of each vertex. Make the moves agree across shared faces. For the smooth maps use a single partition of unity on the source subordinate to the common pieces. Local control of all distances should give equality of every differentiated quadratic form. For necessity use a projection of the tuple to $q+1$ coordinates. A map close to the identity on the cube covers a ball by Borsuk–Ulam, whereas the derivative has rank at most $q$ by equality of the pullbacks.

## Result

`Gromov.EqualMetrics.Folding.map_threshold` and `pair_threshold` establish both equivalences. `MapAudit` imports the full definitions in Mathlib's pseudometric file so Lean can inspect the proof of the private lemma for nonnegativity of distance. The ordinary non-module axiom check and the library audit agree on the standard three axioms. The immersion variant remains separate.
