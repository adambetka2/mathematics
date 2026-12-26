# Smooth targets

## Target fixed on 26 December 2026

[Gromov, Geometric, Algebraic and Analytic Descendants of Nash Isometric Embedding Theorems, pp. 41–42, item 42](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=41) defines infinitesimal invertibility by a differential right inverse depending differentially on the map. The target in this repository is [Gromov.Curved.Conjecture42](../lean/Gromov/Curved/Statement.lean), including the existing definitions of Generic, Inverts, Along and PseudoMetric.

For all integers $n>0$ and $q>n(n+1)/2$, all nonempty Hausdorff second-countable smooth manifolds $M^n,N^q$ without boundary, and every smooth symmetric nondegenerate metric $h$ on $N$ of any signature, there exists a strong Whitney open dense set $U$ of smooth maps $M\to N$ with the following property. There are finite orders $a,b$ and smooth chart rules on open jet sets containing all the relevant jets of maps in $U$, linear in the $b$-jet of a symmetric two-tensor. For every $X\in U$ and every smooth symmetric two-tensor $g$ on $M$, their values at $(x,j^aX,j^bg)$ give a smooth vector field $V$ along $X$ in all charts and $d(X\mapsto X^*h)_X[V]=g$. Both orders work throughout $U$.

Completing this statement would remove the dimensional and metric restrictions on the existing local openness and short homotopy lifting theorems. The first missing pair in [the reduction](../../gromov-42-smooth-targets/PROOF.md) is $11\to67$. The remaining infinite family has $n\ge 3(q-n(n+1)/2+3)$.

## Prior work and approach

[De Leo](https://arxiv.org/abs/1711.01709) considers Euclidean targets. [A finite-jet algebraic iteration for the metric-inducing operator](https://hexagonmath.org/2612.05247v2) specifies closed sources and Euclidean targets. Neither statement covers the target above. I found no resolution for arbitrary smooth pseudo-Riemannian targets in the citation lists for Gromov and De Leo on OpenAlex or in the literature and public Lean searches. This is a search result with incomplete coverage. In particular Semantic Scholar rate limited requests, and direct access to some indexes including LeanSearch and the Erdős problem list failed.

The proposed approach is to follow the formal adjoint along a formal source slice through a specialization of the connection jets. The existing proof can exclude bounded minimal primes, but a smaller prime may impose conditions on high map jets that disappear on specialization. Seek a way to retain the characteristic constraints on a slice where derivatives of high map jets can still be varied. A separate issue for the invariant branch is that the graded annihilator lies in a polynomial ring with infinitely many variables. The Noetherian version of Gabber's theorem in this repository does not directly apply.

## Status after the determinant argument

The [determinant argument](../../gromov-42-smooth-targets/docs/determinant_flow.md) resolves the exception at $11\to67$. The unresolved family starts at $12\to79$. The obstruction to the proposed generalization is the passage from an involutive generic characteristic component to a component on a special Taylor fiber. Passing the bracket to the ideal of a fiber does not in itself give the bracket condition on the radical. In a symplectic plane with coordinates $x,\xi$, the square of $(x,\xi)$ is closed under the bracket of two of its elements and the radical fails this condition. The non-Noetherian ambient ring also prevents a direct use of the Noetherian theorem on the deformed module. A general proof by this route would have to retain additional information about the deformation or the generic component in specialization.
