# Grids and prisms

The locked target is still [Conway's question 2](https://oeis.org/A248380/a248380.pdf), as in [Adjacency rigidity](adjacency_rigidity.md). Existence remains undecided. For a finite simple graph `G` with `G.IsSRGWith 99 14 1 2`, [GridTrade.lean](../lean/Conway99/GridTrade.lean) proves these statements in `Conway99.Cells`.

* `grid_moment` gives $154836+468g\le12B+272U+204P$.
* `grid_trade` gives $1956P+16U\le1641420+396g$.
* `prism_cap` gives $P\le849$.

Here $P$ counts unordered pairs of disjoint triangles with three edges between them, $g$ induced three-by-three rook grids, $U$ squares in no prism, and $B$ ordered bare triples. See [Prism moments](prism_moments.md) for definitions, [Counting prisms by axes](axis_counts.md) for the charts and [Square defects](square_defects.md) for the two charges. There is no symmetry or coverage assumption on the graph.

## The local inequality

At a good root $x$, let $D$ be the number of arcs, $E$ the number of failures of commutation of $I,Q$, and $B_x$ the contribution to $B$ with first vertex $x$. We show
$$
4D\le50+3B_x+4E.
$$
Write $F$ for the sum of weighted sector charges. We have $F\le4B_x+5E$ by `fee_le` and `paid_bound`. With an indegree of two and $D\le20$ we already have $F\ge40$. For $13\le D\le21$ in the remaining diagrams, the updated certificates in [DegreeCertificates.lean](../lean/Conway99/DegreeCertificates.lean) check 99 degree sequences and 1,855 labelled diagrams. Apart from the two cases below they give $16D\le200+3F$ or $D=17$ and $F\ge20$.

The latter suffices because $B_x$ is even by swapping the last two centers, and $E$ is either zero or at least eight. Indeed a failure at $y$ gives failures on its whole $I$ pair and on a second $I$ pair with the same signed parent by `another_break`. The failure at $Q(y)$ gives another four on the opposite sign. See [BareParity.lean](../lean/Conway99/BareParity.lean) and [FaultSize.lean](../lean/Conway99/FaultSize.lean).

## An exterior norm for the cyclic diagram

In the cyclic case of [Counting prisms by axes](axis_counts.md), put $Y=\bigcup Y_i$. Write $a=v_{10}+v_{30}+v_{20}$ as there and $z_s=v_{s0}$ for $s=4,5,6$. Then $a+\sum_s z_s=0$ by the vanishing vector sum at head zero. Set
$$
e(y)=\sum_s z_s(y)^2-a(y).
$$
This has total 84 over all vertices and satisfies $e\ge0$, $e\ge-2a$ by applying $t^2\ge\pm t$ to integers. If one $z_s(y)\ge1$ then $e(y)\ge2$.

Let $T(y)$ indicate that the head of $y$ points to the head of $Q(y)$. The four heads form a tournament, so $T$ has total 36 over the 72 active points. Let $L(y)$ count bare triples from $x,y$ into active points of nonzero head to which the head of $y$ points. Let $C(y)$ count bare triples from $x,y$ into $Z$ if $y$ has nonzero head and be zero otherwise. Then $2\sum(L+C)\le B_x$ because the reverse directions are disjoint.

With $\epsilon(y)$ the indicator of failed commutation, [CycleEnergy.lean](../lean/Conway99/CycleEnergy.lean) proves
$$
2[y\in X]+2T(y)+2[R(y)\in Y]
\le e(y)+2\epsilon(y)+2L(y)+2C(R(y))+2[y\in Y].
$$
For head zero the only positive term possible on the left is $2[y\in X]$, covered by $a=-1$ there. When $R(y)\in Y$ we have $C(R(y))\ge2+a(y)$ by `tally_trip`, so $e(y)+2C(R(y))\ge4$. For $y\in Y$ its own indicator covers $T(y)$. In the remaining case with $T(y)=1$, the tail is some $s\in\{4,5,6\}$. If $Q(y)$ has head zero then $z_s(y)\ge1$ by that edge. Otherwise the sector price is at least one since the mate's tail also points to the target head, so $\epsilon(y)+L(y)\ge1$.

Summing gives `Root.cycle_energy`, namely $12\le 2E+\sum_{y\ {\rm active}} b(y)$. This suffices at $D=18$ using the gap in $E$.

## A four-clique of clean cells

The remaining diagram has $D=14$. The four axes $3,4,5,6$ have clean cells between them. Each points to $0,1,2$ and $2$ points to $0,1$. The cell on $0,1$ is clean. [Zhang's grid analysis](https://github.com/mxym/math/blob/main/research/conway-99/grid-bound-64/pairs.md) lists a stronger computational exclusion of a clean four-clique. Here we derive $B_x\ge2$ for the displayed diagram using its projections and a check on two rows. No external exclusion is assumed.

Suppose $B_x=0$. Each clean cell has a zero vector by the Gram identity. Thus every point whose axes are disjoint from it has a unique neighbor in it, called its projection. A point using just one of the cell's axes has no neighbor in the cell. Label the base cell $C_{01}$ by two bits $p$, and write $\bar p$ for their simultaneous reversal. For every cell $T=C_{ij}$ on the four axes, label its points by their projections into the base. This is a bijection. Opposition in $T$ induces an involution without fixed points on the labels. If it sent $p$ to $\bar p$, the base point at $p$ and the point of $T$ labelled $\bar p$ would give a bare triple with $x$. Neither point sees the other or either of its two triangle partners. Consequently opposition in $T$ flips just one bit, the same bit everywhere. Call the choice of bit the color of $ij$, and write $s_{ij}$ for the flip. See [CellDirections.lean](../lean/Conway99/CellDirections.lean).

Take $y\in C_{l2}$ with $l$ one of the four axes, and choose $i,j,k$ as the others with $R(y)\in C_{k2}$. Write $p$ for the base projection of $y$, $b$ for that of $I(y)$. Let $u,v,w$ be the labels of its projections on $ij,ik,jk$, respectively.

* $p\ne b$. A further common neighbor of $y,I(y)$ besides their triangle partner is impossible. This also applies to $y,R(y)$.
* The entry $u$ lies in $\{p,\bar p,s_{ij}(p)\}$, and likewise in the other two columns with their colors. Otherwise the base point at $p$ and the $ij$ point labelled $u$ have three common neighbors, namely $y$, the base point at $u$ and the $ij$ point labelled $p$.
* The entries are distinct. If two equal $t$, their points are common neighbors of $y$ and the base point at $t$. For $t=p$ only one is allowed. For $t$ adjacent to $p$, the base point at $p$ gives a third. For $t=\bar p$ the absence of a bare triple forces one of $I(y),R(y)$ to project there, again giving a third. Also, when $b\ne\bar p$ none of the entries can be $b$, since $I(y)$ and the base point at $p$ already give two common neighbors. The same restriction applies to the projection of $R(y)$.
* The row for $I(y)$ has the form $t,s_{ik}(v),s_{jk}(w)$ with $t\ne u$. In the last two columns, for the pair of $y$ with the point opposite its projection to avoid giving a bare triple, $I(y)$ or $R(y)$ must see that point. The mate uses $k$, so only $I(y)$ can do this.

[CornerMoves.lean](../lean/Conway99/CornerMoves.lean) checks `two_rows` on two-bit labels. Applying these constraints to both rows gives $u\ne\bar p$ and $t\ne s_{ij}(u)$. Thus $R(y)$ has to see the point labelled $s_{ij}(u)$ in $ij$. Apply the first conclusion to $R(y)$ too. If $u\ne p$ then $u=s_{ij}(p)$ and $R(y)$ projects to $p$ in $ij$. Its base projection cannot be $p$ or a neighbor of $p$ by the common-neighbor restrictions above. It cannot be $\bar p$ by the first conclusion at $R(y)$. This proves $u=p$. Likewise the base projection of $R(y)$ is $s_{ij}(p)$.

The mate of $I(y)$ also has tail $k$. Otherwise the same forced flip in a column containing that tail would give $t=s_{ij}(u)$. Hence $t=b$, and each row avoids the base label of its mate. Now `cross_rows` gives that the color of $ij$ differs from both other colors. There are only two colors, so $ij$ is uniquely determined by $l$, independently of $y$.

It follows that each of the four points in $C_{l2}$ projects to the same label in the base as in $ij$. They use distinct labels, since the base point and the $ij$ point at a label are adjacent and have just one common neighbor. This exhausts the four labels. But $R(y)$ also has equal labels and belongs to a different cell. This is the contradiction in [BlockBound.lean](../lean/Conway99/BlockBound.lean).

## Summation

For a good root $4D\ge84-K_x$ in the notation of [Square defects](square_defects.md). At other roots allow a loss of 34. With $F_x,C_x,L_x,o_x,s_x,r_x$ as there, [ChargeBounds.lean](../lean/Conway99/ChargeBounds.lean) gives
$$
136[r_x>0]+16\sum_a F_x(a)+17\sum_a C_x(a)\le51o_x+68s_x+17L_x.
$$
One extra case is needed. With three singles, either all start at one signed parent and the second charge vanishes, or each start count is at most two and the first charge is a multiple of four at most six.

Sum, cancel the transfers, and use $\sum o_x=8316+36g-12P$ and $\sum(o_x+s_x)=4U$. This gives `grid_moment`. Using `double_bound` gives `grid_trade`. At $P=850$ the latter forces $g\ge54$. The earlier bounds give $U\ge9g-471$ and $36g+U\le1998$, forcing $g=54$ and $U\ge15$. Then `grid_trade` requires $16U\le204$, which is impossible. Lean combines the three inequalities directly for all $P\ge850$.

Build with `lake build +Conway99.GridTrade` from the repository root. In the Conway directory `uv run --with scipy python experiments/axis_costs.py --write` regenerates the degree certificates. Check dependencies using `#print axioms Conway99.Cells.prism_cap` and similarly for the two inequalities.
