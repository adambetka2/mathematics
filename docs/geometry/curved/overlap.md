# Why four normal rows beat three restrictions

[Dimension theorem](../../../results/gromov-42-curved-targets/lean/gromov/curved/overlap/range.lean) · [Earlier selection argument](many.md) · [Exact item 42 statement](../../../results/gromov-42-curved-targets/lean/gromov/curved/statement.lean) · [Curved metrics](../../../results/gromov-42-curved-targets/README.md)

Let $s=n(n+1)/2$ and $r=q-s>0$. [Overlap.range42](../../../results/gromov-42-curved-targets/lean/gromov/curved/overlap/range.lean) proves generic infinitesimal invertibility into every allowed smooth pseudo-Riemannian target when
$$
n\le3r+5.
$$
This includes every $n\le8$. The improvement over [Many.range42](../../../results/gromov-42-curved-targets/lean/gromov/curved/many/range.lean) begins at $11\to68$ and $14\to108$. It is a statement about one finite-order right inverse on an open dense family. It supplies neither a numerical order bound nor a global embedding for a prescribed metric.

## What changes on the new boundary?

It remains to consider $n=3r+5$, $r\ge2$. The [two alternatives](coisotropic.md) have a two-dimensional kernel here. Its conditions cost at least $2(r+2)$, leaving at most $r+1$ restrictions. Set $m=r+2\ge4$. Choose $m$ omitted coordinates with [common pivot rows](../../../results/gromov-42-curved-targets/lean/gromov/curved/overlap/axes.lean). The earlier argument reserving one fixed coordinate now has $m-1$ labels and potentially $m-1$ basis vectors. There need not be a missing label.

Instead use **every ordering** of every triple, all tested by a single finite list of coefficients. Let $O$ measure the remaining restrictions on cubic changes, $W=\operatorname{im}O$. For each label $i$ let $S_i\subseteq W$ be the image of the changes local to row $i$. They leave the normal matrix fixed. For an ordered triple $(i,j,k)$, let $R$ be its skew bracket response, $L=O(\ker R)$. In particular $L$ contains all $S_t$ for labels outside the triple. Its value may depend on the ordering.

Suppose no triple admits a nonzero change in the [separating pencil](pencil.md) while satisfying $O=0$. Each ordered triple then has two properties.

1. **Two dimensions are necessary.** In $W/L$ the sum of the images of $S_j,S_k$ has dimension at least two. These two rows can [produce](../../../results/gromov-42-curved-targets/lean/gromov/curved/many/plane.lean) $P(1,0)$ and $P(0,1)$ before imposing $O$. If the cost modulo $L$ were at most one, a nonzero combination would be free after [subtracting a change in $\ker R$](../../../results/gromov-42-curved-targets/lean/gromov/curved/many/choice.lean).
2. **Some two images intersect nontrivially.** Let $E_{ab}$ be the skew elementary matrix with upper entry $ab$ equal to one. Group the six entries of the triple as $(0,1),(2,3),(4,5)$. Then
   $$
   P(1,0)=E_{04}+E_{12}+E_{35}.
   $$
   Each summand joins distinct rows. [Either incident row](../../../results/gromov-42-curved-targets/lean/gromov/curved/overlap/edge.lean) can produce exactly this change. Their costs coincide modulo $L$ since their responses agree. If all three pairwise intersections were zero, each summand would cost zero modulo $L$. Adding their corrected changes would realize $P(1,0)$.

## The contradiction

[Blocked.size](../../../results/gromov-42-curved-targets/lean/gromov/curved/overlap/four.lean) proves that these two requirements force $\dim W\ge m$. The proof allows a subspace $D$ already contained in every $L$ and proves $\dim W-\dim D\ge m$.

First take four labels and suppose $\dim W-\dim D\le3$. Omitting any label $\ell$ adds $S_\ell$ to the space that can be ignored. By property 1, each $S_\ell$ costs at most one dimension modulo $D$. None costs zero since any two can be the last two labels of a triple. Consequently $\dim W-\dim D=3$. For the triple omitting $\ell$, every ordering forces $L=D+S_\ell$. This equality is derived by dimension, with no assumption that the coordinate choices agree across permutations. In the resulting two-dimensional quotient, property 1 applied to every ordering forces every pair to be independent. This contradicts property 2.

With more labels, choose one $S_\ell$ outside $D$, remove that label and replace $D$ with $D+S_\ell$. Property 1 ensures such a label exists. The other triples still satisfy both requirements, and the dimension available has fallen by at least one. Induction proves the bound.

Here $\dim W\le m-1$. [Move](../../../results/gromov-42-curved-targets/lean/gromov/curved/overlap/move.lean) therefore finds an admissible nonzero pencil change on a triple. [Exclude](../../../results/gromov-42-curved-targets/lean/gromov/curved/overlap/exclude.lean) uses it against the two-layer test for a persistent component and the symmetric-product test for a displaced one.

## Exact remainder

[Overlap.reduced42](../../../results/gromov-42-curved-targets/lean/gromov/curved/overlap/range.lean) reduces the general conjecture to
$$
n\ge9,\qquad 1\le q-s\le\left\lfloor\frac{n-6}{3}\right\rfloor .
$$
At $9\to46$ only three omitted coordinates are guaranteed. There is no fourth label to force the same $L$ for every ordering. At $12\to80$ there are four, but four restrictions are allowed. The dimension argument alone gives no contradiction in either case. Neither calculation gives a counterexample. The [joint matrix argument](coupled.md) subsequently reduces $9\to46$ to the persistent case. The [local square argument](layer.md) excludes it.
