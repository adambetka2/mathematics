# An all-dimension result for a class of curved metrics

[Geometric theorem](../../../results/gromov-42-curved-targets/lean/gromov/curved/background/manifold.lean) · [Test on metric entries](../../../results/gromov-42-curved-targets/lean/gromov/curved/background/metric.lean) · [Sharp threshold](../../../methods/lean/gromov/unification/background.lean) · [General item 42](../../../results/gromov-42-curved-targets/lean/gromov/curved/statement.lean)

Put $s=n(n+1)/2$. For every $n>0$ and $q>s$, [finite_metric](../../../results/gromov-42-curved-targets/lean/gromov/curved/background/metric.lean) gives the full Whitney-open dense family and simultaneous finite-order differential inverse for any admissible source and a smooth nondegenerate metric $h$ on $\mathbb R^q$ satisfying the following sufficient condition. There are finitely many smooth scalar functions $u_1,\ldots,u_d$ such that
$$
h_{ab}\in A=\mathbb R[u_1,\ldots,u_d],
\qquad \partial_i u_j\in A.
$$
Indefinite signature is allowed. The orders of the solver are common to the family of maps. The argument proves that the orders are finite without an explicit numerical estimate.

For instance, take $h=(2+\sin y_1)I$ and $u=(\sin y_1,\cos y_1)$. Differentiation exchanges the two functions up to a sign and all other partials vanish. The factor is at least one. [Periodic.generic](../../../results/gromov-42-curved-targets/lean/gromov/curved/background/periodic.lean) and [ten_fifty_six](../../../results/gromov-42-curved-targets/lean/gromov/curved/background/periodic.lean) check this example, including $n=10$, $q=56$. That pair remains open here for general smooth metrics.

## How to get from the metric to the connection

[Functions](../../../results/gromov-42-curved-targets/lean/gromov/curved/background/functions.lean) and [Inverse](../../../results/gromov-42-curved-targets/lean/gromov/curved/background/inverse.lean) differentiate the inverse identity. For $b=h^{-1}$ one has
$$
\partial_i b=-b(\partial_i h)b.
$$
Consequently adjoining the finitely many entries of $b$ keeps the algebra closed under every partial derivative. The Christoffel formula is polynomial in these entries and the first derivatives of $h$. [Christoffel](../../../results/gromov-42-curved-targets/lean/gromov/curved/background/christoffel.lean) and [Finite](../../../results/gromov-42-curved-targets/lean/gromov/curved/background/finite.lean) then give a polynomial presentation for every connection derivative in the same list of functions. The degrees can grow with the order.

More generally, [Covered](../../../results/gromov-42-curved-targets/lean/gromov/curved/background/manifold.lean) permits a target manifold with a family $C$ of global smooth coordinate metrics on $\mathbb R^q$ agreeing with the actual chart metrics near the corresponding compact cover pieces. Write $a_j(m,y)$ for the values of all connection derivatives on $C\times\mathbb R^q$. The condition [FiniteAlgebra](../../../results/gromov-42-curved-targets/lean/gromov/curved/background/laws.lean) says there is no infinite algebraically independent sequence of polynomials in the functions $a_j$ over $\mathbb R$. One finite presentation common to the family implies it by [Generators](../../../results/gromov-42-curved-targets/lean/gromov/curved/background/generators.lean). A separate presentation on each chart without control across charts would require an additional argument.

## Why the condition works

Let $R=\mathbb R[X,\gamma]$ be the universal jet ring. Intersect the kernels of evaluation on all allowed chart metrics and smooth local maps to get $J_C$. It is stable under every source derivative by the chain rule. Add $J_C$ times the entire row space to the prolonged adjoint equations **before** forming the ideal $I_C$ of value multipliers. [Relative](../../../results/gromov-42-curved-targets/lean/gromov/curved/background/relative.lean) proves that both the adjoint calculation and the conormal projection apply to these enlarged equations.

Suppose a prime $P\supseteq I_C$ lacks the $n+1$ triangular map-jet tests. Then all sufficiently high map partials preserve $P$. Choose any minimal prime $I_C\subseteq Q\subseteq P$. The weighted adjoint for a stable $Q$, or the generic conormal argument for a moving $Q$, forces arbitrarily high map constraints at $Q$. The [specialization theorem](degeneration.md) now gives polynomials $f_i$ in target letters alone, algebraically independent modulo $Q$, that vanish modulo $P$.

Here is the useful reversal. Any polynomial identity satisfied by the actual functions $f_i(a)$ belongs to $J_C\subseteq Q$. Thus independence modulo $Q$ implies independence on the family of actual metrics, contradicting `FiniteAlgebra`. [Comparison](../../../results/gromov-42-curved-targets/lean/gromov/curved/background/comparison.lean) checks this passage. The [finite selection](../../../results/gromov-42-curved-targets/lean/gromov/curved/background/tests.lean) and [transposed program](../../../results/gromov-42-curved-targets/lean/gromov/curved/background/program.lean) give one [uniform chart solver](../../../results/gromov-42-curved-targets/lean/gromov/curved/background/solver.lean). The atlas construction glues it on the target and source.

## Relation to rigidity and lifting

[sharp_background](../../../methods/lean/gromov/unification/background.lean) proves the converse for this class by applying the universal assertion to the identity metric. Away from equality and with the stated source hypotheses, the same strict threshold is equivalent to [localized bending and path tests](../../../results/gromov-77-multiplicity/lean/gromov/freedom/threshold.lean) and to [many inequivalent Euclidean realizations](../../../results/gromov-77-multiplicity/lean/gromov/freedom/multiplicity.lean). These implications use the shared dimension threshold. A Euclidean translation need not be an isometry of a curved target.

The [exact remainder](../../../methods/lean/gromov/unification/background.lean) keeps only the missing dimension pairs and metrics with no such cover. Smoothness alone supplies no bound on algebraic independence of a sequence of functions. In particular counting the $q$ coordinates of a chart would confuse differential rank with algebraic independence.
