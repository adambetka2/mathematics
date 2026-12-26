# Prism moments

The full target remains [Conway's question 2](https://oeis.org/A248380/a248380.pdf), as in [the starting note](adjacency_rigidity.md). Existence is undecided here. All statements below are necessary conditions on a simple graph with Mathlib's `IsSRGWith 99 14 1 2`. None assumes symmetry.

## Counts and bounds

Let $P$ count unordered pairs of disjoint triangles with three edges between them. The edges form a matching because an outside point cannot see two members of a triangle. Thus these pairs are triangular prisms. Let $g$ count induced copies of the three-by-three rook graph and $U$ count squares in no prism.

[PrismBounds.lean](../lean/Conway99/PrismBounds.lean) contains the following statements in `Conway99.Diagonal`.

* `prism_balance` gives $3P\le2079+9g\le3P+U$.
* `prism_grid_bound` gives $27P+36g+U\le24948$.
* `prism_uncovered_bound` gives $39P+U\le33264$.
* `prism_endpoint` gives $P\le851$ or $P=852$, $g=53$ and $U\le36$.

For example, $P=852$ requires $g\ge53$. At $g=54$ the second inequality forces $U=0$, whereas the first requires $U\ge9$. The argument leaves $g=53$ at that endpoint.

These results address a step of [Yongxian Zhang's analysis of uncovered squares](https://github.com/mxym/math/tree/main/research/conway-99-involution/uncovered-squares). The use of independent triples was motivated by [his configuration with no extra edges](https://github.com/mxym/math/blob/main/research/conway-99-involution/uncovered-squares/covered-root/Theorem.md). Here the proof sums moments over all triples and uses no list of induced nine-vertex graphs or solver certificate. The local obstruction in the proof of the first inequality uses the norm argument from [Zhang's nine-set bound](https://github.com/mxym/math/blob/main/research/conway-99-involution/grid-density-gap/README.md).

## One diagonal

Use ordered nonedges $(x,y)$, of which there are $99\cdot84=8316$. Write $C_{xy}=N(x)\cap N(y)=\{a,b\}$. At $x$ mark the third vertices of the triangles through $xa$ and $xb$. These two vertices form $X$. Do the same at $y$ to obtain $Y$. Write $p$ for the number of edges from $X$ to $Y$. Each such edge completes a prism through the diagonal. Conversely each prism contributes twelve ordered diagonals, giving $\sum p=12P$. Every nonedge is a diagonal of exactly one square. The number of ordered pairs with $p=0$ is $4U$.

Take as third center any vertex $z$ outside both closed neighborhoods and adjacent to neither $a$ nor $b$. There are 51 choices. The pairwise common-neighbor sets of these three independent centers are disjoint sets of size two. For $i=x,y,z$ let $r_i$ count edges between the two sets whose pairs include $i$. For example, $r_x=|N(z)\cap X|$. Let $s_z$ count the edges from $X$ to $Y$ with both endpoints adjacent to $z$. Define $s_x,s_y$ by cyclic permutations. Write $c=[r_x=r_y=r_z=2]$.

With $x,y$ fixed the following hold, with sums over $z$.

$$
\sum r_x=20+p,\quad \sum r_xr_y\le6-p,\quad
\sum [r_x=2]\le1,\quad \sum s_z=p.
$$

For the first identity, over all vertices start with the weight one and subtract the numbers of contacts with $\{x,y\}$ and with $C_{xy}$. Add one on each of $\{x,y\},C_{xy},X,Y$. This gives the indicator of the allowed third centers. Sum this indicator against the number of contacts with $X$ using the common-neighbor counts. For the product inequality, the four pairs in $X\times Y$ have $8-p$ common neighbors with multiplicity, including contributions from $a,b$ which are excluded. The two vertices in $X$ have only one common neighbor other than $x$. Finally the triangle completing any edge from $X$ to $Y$ has its third vertex among the allowed centers.

## The triple inequality

Set
$$
K=1-\sum_i r_i+\sum_{i<j}r_i r_j+\sum_i [r_i=2]-\sum_i s_i .
$$

Pointwise $K\ge4c$. Each $s_i$ is bounded above by each $r_j$. If the three $r_i$ are one, two positive $s_i$ would force an edge to have two common neighbors. These bounds suffice by checking the possible integer values from zero to two in [TriplePenalty.lean](../lean/Conway99/TriplePenalty.lean).

To account for $U$, put $B=r_xr_y+[r_x=2]+[r_y=2]$. At every diagonal $\sum B\le8-p$. At $p=0$, $s_z=c=0$ and the pointwise inequality strengthens to
$$
K-B\ge 1-r_x-r_y-[r_x=r_y=0]r_z .
$$
The last term sums to at most 18. Indeed it can use only edges between the unmarked private neighbors of $x$ and $y$. There are $18+p$ such edges, and each has a unique triangle completion. This gives
$$
4\sum c+[p=0]\le 8-p+\sum(K-B).
$$
When summed over ordered triples, the last summand can be replaced by $1-3r_x+2r_xr_y+[r_x=2]-3s_z$ by cyclic symmetry. Its sum over $z$ at a fixed diagonal is at most $4-8p$. Altogether
$$
9\sum p+4\sum c+4U\le12\cdot8316.
$$
[GridIncidence.lean](../lean/Conway99/GridIncidence.lean) gives $\sum c=36g$. A triple with $c=1$ gives a nine-set of internal degree four, and conversely each of the 36 ordered diagonals in such a set gives exactly one such triple. [GridRecognition.lean](../lean/Conway99/GridRecognition.lean) proves equivalence to an induced copy of the Mathlib box product $K_3\square K_3$. [PrismIncidence.lean](../lean/Conway99/PrismIncidence.lean) gives the factor 12 for actual pairs of triangles. `uncovered_iff` characterizes the four-sets counted by $U$ by noncontainment in every prism.

## Opposite corners

At fixed $x$, send $y$ to the second common neighbor $w$ of the two marks in $X$. This is an involution on the nonneighbors of $x$. If $p(x,y)=2$ and $p(x,w)>0$, then $w$ sees at least one mark at $y$. It must see both. Otherwise $x,y,w$ and the six points in $C_{xy},X,Y$ have 17 edges. The degree-three vertices $w$ and the remaining mark at $y$ have a shared neighbor of internal degree four.

To see why this is impossible, for a nine-set $S$ with 17 edges put $v=A1_S-3\cdot1_S-\mathbf1$. Then $Av=-4v$, $\sum v=0$ and $\|v\|^2=14$. The total mass of either sign is at most seven, so $|v_i|\le1$. For $N=\{v=-1\}$, let $d_i$ count neighbors of $i$ in $N$. Pointwise $d_i(d_i-1)\ge6(v_i^2+v_i)$, and the sum of the left side is at most 84 by counting common neighbors of pairs in $N$. The right side sums to 84. Thus every zero entry has at most one neighbor in $N$, contradicting the shared neighbor. See [NineMoments.lean](../lean/Conway99/NineMoments.lean).

Consequently $p(x,y)+p(x,w)$ is at most two plus the number of closed triples on those two ordered diagonals. Summing and dividing by two gives $12P\le8316+36g$. In the other direction, a diagonal in a grid has two prism directions, giving $8316+36g\le12P+4U$.

## Two prism directions

In the same namespace [DoubleDirections.lean](../lean/Conway99/DoubleDirections.lean) gives two further inequalities. Let $B_0$ count **ordered** triples as above with $r_x=r_y=r_z=0$. Each unordered triple determining this nine-vertex configuration contributes six.

* `double_bound` gives $180P+24U+B_0\le149688+72g$.
* `square_trade` gives $9P+U\le7676$.

Here is the additional count. Put $F_x=[r_x=2]\min(r_y,r_z)$, with $F_y,F_z$ defined cyclically. The triple inequality strengthens to
$$
F_x+F_y+F_z+[r_x=r_y=r_z=0]\le K+2c .
$$
For example, if $r_x=r_z=1$ then $s_y$ and $s_z$ cannot both be positive. The precise implication is `incompatible_sum` in [TripleFork.lean](../lean/Conway99/TripleFork.lean).

Take a diagonal $(x,y)$ with $p=2$. In either order call the two marks at $y$ by $u,v$. These are nonadjacent. The two common-neighbor sets $C_{xu}$ and $C_{xv}$ each consist of one member of $C_{xy}$ and the mark from $X$ on the other side. Thus $(x,u,v)$ is an eligible triple with $r_x=2$. How often can that ordered triple arise? The original $y$ must be a neighbor of $v$ marked at $u$ for the pair $(u,x)$, and must also be a neighbor of $u$ marked at $v$ for $(v,x)$. This gives the bound $\min(r_u,r_v)$. Therefore $\sum F_x\ge2\#\{(x,y):p=2\}=2(12P+4U-8316)$. Summing the pointwise inequality proves the first bound. Combining it with `prism_grid_bound` gives the second. At $P=852$, $24U+B_0\le144$, so $U\le6$.

## Switching at 852 prisms

[ExceptionalSquares.lean](../lean/Conway99/ExceptionalSquares.lean) proves `square_endpoint`. If $P=852$, then $g=53$, $U=0$ and $B_0\le144$. Moreover `no_exceptional` says each ordered diagonal has precisely one prism direction plus the number of grids containing it. These are necessary conditions. They do not exclude 852 prisms.

The switching idea comes from [Zhang's argument at 53 grids](https://github.com/mxym/math/blob/main/research/conway-99-involution/uncovered-squares/Switch.md). The bound of six allows a short count on the vertices of the uncovered squares. Assign a square the sign $1+c'-p$, where $c'$ counts its containing grids. The sign is independent of the chosen diagonal, as both the prisms and grids being counted contain the square. At equality in the opposite-corner bound the signs in each opposite pair sum to zero. A sign on edge $xa$ therefore occurs with opposite sign on $xb$ if $xab$ is a triangle. Going around the triangle in the other direction shows the original sign occurs on $xb$ as well.

Let $A$ be the set of vertices in uncovered squares. Each $x\in A$ sees at least four others in $A$, the two adjacent corners in a square and their mates in the triangles through $x$. At least three uncovered squares contain $x$. In fact the two mates must be used by further uncovered squares, and these must be distinct since the square using both mates has the opposite sign. Thus $3|A|\le4U\le24$. On the other hand, counting length-two walks within $A$ gives $|A|\ge9$ whenever $A$ is nonempty. Hence $A$ is empty.
