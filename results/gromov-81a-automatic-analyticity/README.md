# 14. G81A, automatic analyticity

Source — [G81A, automatic analyticity](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=70)

## Target from the shortlist

**Direct negative range.** A regular analytic immersion with a nontrivial supported bending gives a smooth nonanalytic isometric immersion. Use an analytic approximation to a generic immersion of a sphere, with the metric it induces. See [proof note G](../../docs/plan/targets.md).

## Statement check

[Gromov p. 70, question 81A](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=70)
asks for conditions implying analyticity on a closed simply connected analytic
Riemannian manifold. It does not assert an unconditional conjecture.
A search of the repository and public results for Gromov 81A, Lean and
nonanalytic isometric immersions found no matching formalization.

Test the standard round sphere of dimension n = m + 1 ≥ 2 in Euclidean
coordinates, with target dimension n + 2 + k for any k ≥ 0. The proposed
necessary consequence of automatic analyticity tests an analytic arc on the
sphere. The map extends smoothly to all ambient coordinates, preserving
the entire Euclidean quadratic form on differentials, hence in particular
its restriction to tangent vectors. No genericity or substantiality
assumption is imposed. The statement concerns the explicit sphere equation
and analytic arcs, without formalizing the topology of spheres.

## Result

[Lean proof](lean/analyticity/proof.lean) and [audit](lean/analyticity/audit.lean). Replace the first Euclidean
coordinate t by a plane curve with velocity
$(\sqrt{1-b(t)^2}, b(t))$, where $b(t)=\tfrac12\exp(-1/t)$ for positive
t and zero elsewhere. This has unit speed. The analytic arc
$(t,\sqrt{1-t^2},0)$ on the sphere exposes the second component, whose
derivative is not analytic at zero. This explicit construction bypasses
genericity and analytic approximation.

Consequently automatic analyticity fails on round spheres for all
$n\ge2$ and $q\ge n+2$, in particular throughout $q>n(n+1)/2$.
This answers the negative range in the shortlist. It gives no classification
of sufficient conditions, no result for generic metrics, and no answer to
81B or 81C. No priority claim is intended.
