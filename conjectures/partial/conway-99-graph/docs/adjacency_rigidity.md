# Adjacency rigidity

I am working on the full [Conway problem, question 2](https://oeis.org/A248380/a248380.pdf) on 26 December 2026. The target stays `Conway99Problem` in [Statement.lean](../lean/Conway99/Statement.lean). Does a simple graph on 99 vertices exist in which each edge lies in exactly one triangle and each nonedge is a diagonal of exactly one quadrilateral? The equivalent Mathlib parameters are 99, 14, 1, 2. A construction or a contradiction would settle existence even for the asymmetric case, which the restrictions on automorphisms leave open. [Brouwer's table](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html) still lists this case as undecided.

One possible attack follows the anchoring question in [the structural notes](structural_notes.md). Compare two possible completions after fixing all edges meeting an anchor set. The unknown rows must give the same common-neighbor counts against every anchor. Use the first two moments of the neighborhood counts of the removed and inserted sets to test whether a change is possible. The aim is to turn these constraints into forced decisions in a construction or an obstruction. A uniqueness result alone would leave existence open.

## The threshold

[LocalRigidity.lean](../lean/Conway99/LocalRigidity.lean) works directly with Mathlib's `SimpleGraph.IsSRGWith 99 14 1 2` on any finite vertex type.

* `Conway99.Rigidity.unique_completion` says that two such graphs agreeing on every pair with at least one endpoint outside a set of at most 25 vertices are equal. In particular any 74 complete rows determine the labelled graph.
* `Conway99.Rigidity.sharp_completion` says that given such a graph there is a different labelled graph with the same parameters agreeing outside a principal block of order 26. The proof exchanges two nonadjacent vertices. Their neighborhoods have two common elements and twelve private elements each. The two exchanged vertices and these 24 private neighbors suffice. This construction gives isomorphic graphs and assumes the existence of the starting graph.

These are partial results. The set of 74 rows can be chosen arbitrarily. The earlier rank argument in the structural notes uses a specially chosen set of 44 rows.

## Separating two rows

Let $S$ consist of exactly the rows on which the graphs $G,H$ differ and put $m=|S|\le25$. Suppose $v\in S$. Write $P,N$ for the sets of neighbors removed and inserted in changing row $v$ from $G$ to $H$. They have the same size $t>0$ and are disjoint subsets of $S$ missing $v$. Let $p(x),n(x)$ count neighbors of $x$ in $P,N$ in $G$. Then $p=n$ outside $S$ by comparing common neighbors with $v$.

For subsets $X,Y$ let $e(X,Y)$ count ordered adjacencies from $X$ to $Y$ in $G$, and $d_X$ count neighbors in $X$. Double counting gives
$$
\sum_x d_X(x)=14|X|,\qquad
\sum_x d_X(x)d_Y(x)=12|X\cap Y|+2|X||Y|-e(X,Y).
$$
The integer expression $3p+3n-p^2-n^2-4pn$ is at most two, at most zero outside $S$, and equals $3t-t^2$ at $v$. Summing gives
$$
2m\ge 60t-12t^2+(t-1)(t-2)+e(P,P)+e(N,N)+4e(P,N).
$$
This excludes $2\le t\le4$. At $t=1$ the two singleton vertices must be nonadjacent, so $p=n=0$ at both. Removing these two vertices from the counting set would still require at least 24 others. Thus $t\ge5$ ([AdjacencyRigidity.lean](../lean/Conway99/AdjacencyRigidity.lean), `row_change`).

In particular $11\le m\le25$. If every vertex of $S$ has internal degree at least six, summing $(d_S-2)^2\ge16\mathbf1_S$ and using $e(S,S)\ge6m$ gives $2m^2-66m+396\ge0$, impossible throughout this interval. Choose $v$ of internal degree five. Then $t=5$ and $P,N$ are its full internal neighborhoods in $G,H$.

## The five-neighbor case

Use a prime for counts in $H$. Write $U=P\cup N$, $u=p+n$, $a=e(S,P)$, $b=\sum_{x\notin S}p(x)(p(x)-1)$, $i=e(P,P)$, $j=e'(N,N)$ and $d=e(N,N)$. Then $b,i,j$ are even, $b,d\ge0$, and $e(S,N)=e'(S,N)=a\ge25$. Comparing common neighbors with $v$ inside $S$ gives
$$
p+\mathbf1_P=d'_N+\mathbf1_N\le2\qquad(x\in S\setminus\{v\}).
$$
Consequently $e(N,P)=5+j$. On $S$, the pointwise inequality
$$
p^2+\mathbf1_Pp+\mathbf1_N\le2p+\mathbf1_N d'_N+15\mathbf1_{\{v\}}
$$
gives $30\le a+j+b$ after summing and inserting the moments. Swapping the graphs gives $30\le a+i+b$.

Finally $\sum_x(u^2+\mathbf1_Uu)=320$. Outside $S$, $u=2p$, so this part contributes $280-4a+4b$. At $v$ the contribution is 25. On $P$ use $u^2+u\ge l u-(2l-6)$ for $l=4,6$, on $N$ use $u^2+u\ge5u-4$, and on the remaining vertices of $S$ use $u^2\ge ru-(r^2-1)/4$ for $r=3,5$. Since $e(P,U)=i+j+5$ and $e(N,U)=j+d+5$, the three choices $(r,l)=(5,4),(5,6),(3,6)$ give
$$
6a+4b-(i+j)\le6m+9,\qquad
6a+4b+i+j\le6m+19,\qquad
2a+4b+3i+5j+2d\le2m+33.
$$
The first two imply $6(a-25)+4b\le14$. If $a+b\le27$, both $i,j$ are at least four, contradicting the third inequality when $a+b\ge26$, and at least six when $a+b=25$. Otherwise $a=26,b=2$ and the first two force $i+j=5$, impossible. [RowMoments.lean](../lean/Conway99/RowMoments.lean) proves the inequalities and closes the integer system in `row_obstruction`.
