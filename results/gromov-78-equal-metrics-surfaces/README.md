# 5. G78, equal metrics

Source — [G78, equal metrics](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=69)

## Target from the shortlist

**Direct for arbitrary finite tuples on closed orientable surfaces in seven coordinates.** Extend from an embedded surface to three-space, apply the [public Euclidean tuple theorem](../gromov-78-equal-metrics/lean/gromov/equal_metrics/gromov78_tuples.lean#L1711), and restrict. The torus case itself is already public in Lean and is excluded.

## Statement check

[Gromov 78, p. 69](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=69)
asks for approximation of arbitrary continuous tuples by maps with equal
induced metrics. The public Lean
[tuple theorem](../gromov-78-equal-metrics/lean/gromov/equal_metrics/gromov78_tuples.lean#L1711)
supplies individual smooth immersions on Euclidean space and the torus.
A search of the project and public Lean results for Gromov 78 and closed
orientable surfaces found no matching embedded-surface version.

The proposed formal statement gives uniform approximation in the project's
finite coordinate maximum norm. It assumes an injective smooth immersion
into three-space. Compactness makes this an embedding. The classical input
that every closed orientable smooth surface admits such an embedding is
separate. Mathlib's general compact Whitney theorem supplies no such
dimension bound. Multiplicity alone would not ensure approximation of
independently prescribed target maps.

## Result

[Proof](lean/equal_metrics/proof.lean) and [audit](lean/equal_metrics/audit.lean). For a compact source with an
injective immersion into $\mathbb R^d$, every finite tuple admits such
approximations for $q>d(d+1)/2$. Extend each continuous map using Tietze,
apply the Euclidean theorem on the compact image, then pull the metric
equality back along the embedding. The chain rule gives injectivity for
each differential separately.

Taking $d=3$ gives $q=7$. The usual [compact orientable surface embedding
theorem, p. 2](https://www.cse.lehigh.edu/~sxie/lecture_notes/diff_manifolds/lecture10.pdf#page=2)
supplies the missing hypothesis on paper. Lean verifies the implication
from the embedding and does not formalize that topological input.
