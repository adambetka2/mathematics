# Extending independent triples

The target remains [Conway's question 2](https://oeis.org/A248380/a248380.pdf), as in [Adjacency rigidity](adjacency_rigidity.md). Existence stays open here. The statements below are in [TripleExtension.lean](../lean/Conway99/TripleExtension.lean) in `Conway99.Independent`.

* `triple_extension` says that in a finite simple graph `G` with `G.IsSRGWith 99 14 1 2` every independent set of three vertices is contained in an independent set of fifteen vertices.
* `indep_bounds` gives $15\le\alpha(G)\le22$.
* `independent_fifteen` applies to any finite simple graph on at least 98 vertices with maximum degree at most 14 in which the endpoints of every edge have at most one common neighbor. It has an independent set of size 15.

[Cinna Davis's argument](https://github.com/1337isnot1337/conway-99/blob/main/research/independent-sets/hemisphere.md) gives fourteen independent vertices including a whole transversal of seven pairs in any prescribed neighborhood. This motivated examining the independence number. The transversal condition is distinct from prescribing three independent vertices anywhere in the graph. The method below uses neighborhood deletion as in [the edge bounds for triangle-free Ramsey graphs](https://www.cs.rit.edu/~spr/PUBL/e3k12.pdf) and tracks surviving triangles as well.

## The deletion inequalities

Write $H$ for an induced subgraph of order $n$ and $H_x$ for the result of removing a vertex $x$ and its neighbors. Let $d_x$ be its degree in $H$ and $r_x$ twice its number of triangles there. Put $D=\sum d_x=2e$ and $R=\sum r_x=6t$, with $e,t$ the numbers of edges and triangles. Since every edge is in at most one triangle, $r_x$ is even and $0\le r_x\le d_x$. The local and summed identities in [NeighborhoodDeletion.lean](../lean/Conway99/NeighborhoodDeletion.lean) are
$$
\begin{aligned}
 D(H_x)&=D-2\sum_{y\sim x}d_y+r_x,\\
 R(H_x)&=R-3\sum_{y\sim x}r_y+3r_x,\\
 \sum_xD(H_x)&=\sum_x((n-2d_x)d_x+r_x),\\
 \sum_xR(H_x)&=\sum_x(n+3-3d_x)r_x.
\end{aligned}
$$
In the second line an outside vertex sees at most one vertex of a triangle. At a vertex of the triangle itself the neighbor sum would remove the triangle twice, explaining the correction.

For each $k$ choose nonnegative edge and triangle weights $a_k,b_k$ and a function $F_k(n)$ such that
$$
 \alpha(H)\le k\quad\Longrightarrow\quad
 U_k(H)=3a_kD+b_kR\ \ge\ 6F_k(n).
$$
The base $k=0$ only requires $F_0(0)=0$. At the next step every $H_x$ has independence number at most $k-1$. Define
$$
 W_k(d,r)=3a_kd+b_kr,\qquad
 V(d,r)=W_{k-1}\big((n-2d)d+r,(n+3-3d)r\big).
$$
For each $k,n>0$ the certificate supplies integers $p>0,q\ge0$. Check
$$
 6p(F_k(n)-1)< n\left[pW_k(d,r)+q\left(6F_{k-1}(n-d-1)-V(d,r)\right)\right]
$$
for $0\le d\le14$ with $d<n$. The expression is affine in $r$, so the two endpoints $0,2\lfloor d/2\rfloor$ suffice. Sum over $x$ with $(d,r)=(d_x,r_x)$. The terms with $q$ have nonpositive sum by induction and the deletion identities. Hence $U_k(H)>6(F_k(n)-1)$. Divisibility by six proves the claim.

[DeletionWeights.lean](../lean/Conway99/DeletionWeights.lean) proves this rule. [DeletionBounds.lean](../lean/Conway99/DeletionBounds.lean) checks the integers for $k=1,\ldots,14$ and $n\le98$ in the Lean kernel. For example $F_{14}(98)>3000$ with weights $(4,1)$. But $D,R\le98\cdot14$, so $12D+R<6\cdot3000$. This gives `independent_fifteen` by taking any 98 vertices.

## Prescribing three vertices

Now use the graph parameters. Delete successively at $x,y,z$ from an independent triple. After the first deletion every remaining vertex has degree 12 and $r=10$. Indeed two of its neighbors are lost, so $r\ge10$, and the sum of $r$ is 840 on 84 vertices. After the second deletion there are 71 vertices, $D=730$ and $R=510$. Each vertex now has degree 10 or 11. Of its two common neighbors with $y$ at least one survived the first deletion, since two common neighbors of an independent pair cannot have a third common neighbor besides that pair. Also $6\le r\le10$ since at most two more neighbors were lost.

Write $d$ for the degree of $z$ at this stage. By the local deletion inequalities the new order is $70-d$, the new $D$ is at most $740-20d$ and the new $R$ at most $540-18d$. The weights at $k=11$ are $(2,1)$, so $U_{11}=6D+R$. This gives the two contradictions in [TripleCounts.lean](../lean/Conway99/TripleCounts.lean).

| $d$ | remaining order $n$ | upper bound on $U_{11}/6$ | $F_{11}(n)$ |
| --- | --- | --- | --- |
| 10 | 60 | 600 | 611 |
| 11 | 59 | 577 | 579 |

Thus twelve more independent vertices are available. For the upper bound in `indep_bounds`, `independent_moment` gives, for an independent set $S$ of size $s$ with neighbor counts $d_S(x)$,
$$
\sum_x(11d_S(x)+44[x\in S]-2s)^2=154s(22-s).
$$

Run `lake build +Conway99.TripleExtension` from the repository root. Check `#print axioms Conway99.Independent.triple_extension` and similarly for the other statements. In the Conway directory `uv run --with numpy python experiments/deletion_bounds.py` compares the checked table with a regenerated one. The option `--write` rewrites the table. The generator batches the orders in NumPy and searches rational $q/p$ using the slopes of the lower envelope of the affine tests. Only the displayed inequalities need to hold.
