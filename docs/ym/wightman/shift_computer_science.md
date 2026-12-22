# The two-slice event inequality in computer science

The target is [equation (3)](shift_resolvent.md#3-direct-binary-version-and-a-wilson-bound). This note is a paper deduction from published preprints. It does not claim a continuum bound.

The [collective SU(2) calculation](shift_collective.md) applies the block theorem inside the signed geometric estimate, extending the binary bound through inverse coupling 0.51.

## Exact cut formulation

Write X,Y for the two groups of pins, with law π. In a finite discretization respecting the spatial shifts, use a bipartite graph G with edge weights π(x,y). On the same vertices put a demand graph H with edges distributed as (X,S^J X), where J is independent uniform on the finite translation group. Merge opposite orientations by adding their masses. Then the cut with left side A and right side B has G-capacity Pr(A(X) ≠ B(Y)), while its H-capacity is D(A). Work with the gauge quotient or restrict the cuts to invariant events.

Thus the optimal K is the reciprocal of nonuniform sparsest cut with positive demand, using these normalizations. See [Koutis, Miller and Peng](https://arxiv.org/abs/1412.6075). Their general comparison depends also on ordinary expansion. The exact restriction here to the complement of the orbit average P uses translation equivariance, as in the earlier note. The same cut identity works directly with probability measures without a discretization. [Relative expanders](https://arxiv.org/abs/1402.1481) study related Poincaré inequalities for particular families of graphs.

## A sufficient result for fundamental SU(2)

Apply [Leake and Li, Theorem 3, Lemma 13 and Lemma 23](https://arxiv.org/pdf/2611.05228) to individual link variables on a periodic four-dimensional lattice of sides at least five. Use weight exp(β Σ ReTr(U_p)/2). The joint density is strictly positive and bounded above and below at fixed volume, so the single-site dynamics has only constants in its kernel.

Two unfrozen links are conditionally independent unless they share a plaquette. If they do, identify SU(2) with the unit sphere in four dimensions. Inversion, left multiplication and right multiplication by fixed unit quaternions are orthogonal. Thus the shared plaquette contributes β x·Oy for some orthogonal O and every other incident plaquette contributes a linear external field. Rotate y to absorb O. Lemma 23 gives maximal correlation at most β/4 for this two-spin law, uniformly in the external fields. This use only needs the *conditional pair* to be of O(4) type.

Each link lies in six plaquettes with three distinct other links each. The comparison matrix A is β/4 times the 18-regular link adjacency matrix. Put θ=9β/2. When θ<1 the theorem bounds maximal correlation of arbitrary disjoint blocks by the normalized off-diagonal norm for the Schur complement C of I−A on their union. This norm is at most θ. Indeed C has eigenvalues in [1−θ,1+θ] by inversion, principal compression and inversion again. For vectors x,y on the two disjoint blocks normalize xᵀCx=yᵀCy=1 and set z=|xᵀCy|. The vectors x±y have identical Euclidean norms and energies 2±2z up to order. Hence (1+z)/(1−z)≤(1+θ)/(1−θ).

For F=(1−P)1_A, the best squared error predicting F from Y is at least (1−θ²)‖F‖². The candidate (1−P)1_B has error at most Pr(A△B), since the simultaneous orbit projection is orthogonal. Also D(A)=2‖F‖². This gives
$$
 K=2/(1-(9β/2)^2),\quad 0≤β<2/9 .
$$
No block size occurs. This statement concerns the binary test, not improvement of the fixed-coupling transfer range in [the curvature calculation](shift_curvature.md).

## Why increasing the coupling breaks the individual-link comparison

For each adjacent pair separately one can pin the other links so both external fields vanish. Leave the two other sides of the common square at identity. For each free edge the five other incident faces each have a private opposite parallel edge. These ten control edges are distinct and none enters any other face in the list. For parallel free edges the other square in their common plane points outward, and lateral translates of the two edges remain distinct. For perpendicular free edges the only other face in their plane extends on the opposite side of the corresponding edge. The off-plane control edges are displaced out of this plane. Set the remaining links to identity and choose the five oriented coefficients for each field to be the five fifth roots of unity in a quaternion circle, inverting if required. They sum to zero. The pinnings may differ across matrix entries. Strict positivity and continuity extend lower bounds to the essential supremum.

After rotation the pair law is proportional to exp(β x·y) on two unit 3-spheres with uniform marginals. Linear-coordinate correlation equals the tilted mean of u=x·y with base density proportional to √(1−u²) on [−1,1]. It increases to 1 (its derivative is the tilted variance). At β=1/4 the numerator normalized by base mass is at least β E[u²]=1/16 by symmetry and sinh(z)≥z for z≥0. The denominator is at most cosh(1/4)≤16/15 by the power series. Thus the correlation is at least 15/256>1/18. The all-ones Rayleigh quotient forces λmax(A)≥270/256>1 at every β≥1/4. Numerically the linear obstruction already starts at β≈0.2226808855, from 18 I₂(β)/I₁(β)=1. Only the rational estimate is needed for the obstruction.

This excludes the direct all-pinnings individual-link comparison. It does not preclude a comparison after blocking, gauge reduction, or restriction to translation-varying functions. [Peyre's dependent tensorization](https://arxiv.org/abs/1004.1602) is relevant when conditional correlations can be controlled. Conditional independence given a common wall alone leaves the wall contribution unrestricted.
