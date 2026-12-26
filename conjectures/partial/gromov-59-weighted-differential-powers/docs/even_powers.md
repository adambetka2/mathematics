# Even real powers

[Gromov, question 59 on p. 50](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=50) asks which symmetric differential forms of degree $p\ge3$ on Euclidean space admit finite decompositions $\sum_i\psi_i^p(d\varphi_i)^p$ with polynomial or entire holomorphic data. The existing [results](../PROOF.md) classify complex polynomials, entire holomorphic data on complex Euclidean space and odd real powers. For even real powers they give only nonnegativity. The source asks for a characterization without specifying its form.

I found no solution of the even real polynomial case in the OpenAlex list of citations, preprint, registry and Lean-library searches. [Sums of even powers of polynomials](https://arxiv.org/abs/2311.07356) concerns scalar polynomials. Here an atom must have the differential factor. Direct access to Semantic Scholar, DataCite and LeanSearch was limited. This search does not establish priority.

## Target fixed on 26 December 2026

For $n\ge0$, even $p\ge2$ and any $d\ge0$, take $T(x,v)$ separately polynomial of degrees at most $d$ in $x$ and $p$ in $v$. This includes every polynomial symmetric $p$-form for some $d$. Take the fixed grid
$$
G=\{0,\ldots,d\}^n\times\{0,\ldots,p\}^n .
$$
For each pair of real polynomials $P,Q$ of combined total degree at most $\lfloor d/p\rfloor+1$ put $A_{P,Q}(x,v)=(P(x)dQ_x(v))^p$. The target is equivalence of the following three conditions.

1. $T$ admits a global polynomial decomposition as in question 59, with no bounds on the data.
2. Every real array $c$ on $G$ satisfying $\sum_G c A_{P,Q}\ge0$ for every one of these pairs satisfies $\sum_G c T\ge0$.
3. At most $|G|+1$ such pairs suffice to give $T$ on the grid.

In particular the second condition tests the form by inequalities without solving for any decomposition. The third is a finite system of polynomial equations with bounds that depend solely on the input degrees and dimension. A second target is a pointwise positive definite form already expressible as a sum of powers of polynomial covectors at every point which fails these conditions on the plane. The exact Lean targets are in [Grid.lean](../lean/WeightedPowers/Grid.lean).

## Proposed proof

Even powers prevent cancellation in the highest homogeneous part, giving separate bounds on the degree of every nonzero weighted gradient. Use the usual derivative degree drop to get the combined bound on each pair. A grid determines a form of these degrees. For the converse in the dual criterion, prove closedness of the cone on the grid by taking polynomial pairs on unit spheres with the constant part of the potential removed. No such pair gives the zero array. Convex separation and Carathéodory's theorem should then give both converses. For the example add $(x_1 v_2-x_2 v_1)^p$ to $v_1^p+v_2^p$ and test on radial vectors.

## Sign convention

The passage before question 59 asks for positive potentials for positive forms in a related formula. Question 59 does not specify that condition. [Signs.lean](../lean/WeightedPowers/Signs.lean) separately fixes the grid criterion with strict positivity required on the potential, the weight, both or neither for even real powers. It uses the finite equation test because a cone with strict positivity constraints need not be closed.
