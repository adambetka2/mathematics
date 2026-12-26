# Common immersions

[Gromov, item 78](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=69) asks when tuples of continuous maps from all smooth $n$-manifolds into Euclidean $q$-space admit approximation by $C^r$ maps inducing equal metrics. The Nash–Kuiper comparison motivates requiring every pullback to be positive definite. The subsequent observation concerns pairs in the analytic category. The [map statement](equal_pullbacks.md) allows a degenerate tensor.

## Target

For every $n\ge1$, $q\ge 2n$, every positive finite $k$, every nonempty Hausdorff second-countable smooth $n$-manifold without boundary, every continuous $k$-tuple into $\mathbb R^q$, every compact subset and every $\epsilon>0$, find global smooth immersions with the same induced Euclidean metric everywhere and with errors below $\epsilon$ on the compact subset. Include the existing smooth pair target with immersion.

The original item singles out $q$ much smaller than $n(n+1)/4$. The proposed linear sufficient range reaches these dimensions for large $n$. The previous results here for smooth tuples give a quadratic bound on Euclidean space and the torus. The searches for the map statement, extended to isotropic immersions and smooth congruence, found no proof of this range for arbitrary manifolds. Searches for formal proofs of isotropic immersion also return unrelated contact and symplectic notions. This target is a partial result for the full immersion question. It leaves $n<q<2n$ separate.

## Approach

Use the folded grid from the map argument. Replace rounding of fixed width by radial projection onto the $q$-skeleton with variable width determined by the next closest half integer. At a point in the intersection of several compact pieces, choose enough common centers to span its affine hull. Allow signed changes to the averaging weights, vanishing to first order outside the neighborhoods where the respective centers are compatible. Perturbations using a background immersion can change the derivative in all directions of that affine hull. Vary both the grid shift and the weights. In the rank defect test a nonzero tangent vector can be normalized by one coordinate. Hull dimension lost from the derivative equations is recovered by the grid incidence equations. Use the repository's bound on the Hausdorff dimension of regular zeros.

## Result

`Gromov.EqualMetrics.Folding.immersion_range` and `pair_immersion_range` establish the sufficient range above. The proof and axiom checks are in [the main record](../PROOF.md). This is uniform approximation for compact manifolds. For noncompact manifolds it controls arbitrary prescribed compact sets. The question on p. 69 leaves the topology implicit. The argument does not give a single approximation for a variable tolerance on a noncompact manifold.
