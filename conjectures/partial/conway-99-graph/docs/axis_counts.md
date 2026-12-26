# Counting prisms by axes

The target remains [Conway's question 2](https://oeis.org/A248380/a248380.pdf), as in [the starting note](adjacency_rigidity.md). These are partial results. The existence question remains open here.

For any finite simple graph `G` with Mathlib's `IsSRGWith 99 14 1 2` let $P$ count unordered pairs of disjoint triangles with three edges between them, $g$ count induced copies of the three-by-three rook graph, and $B$ count the ordered triples denoted by $B_0$ in [Prism moments](prism_moments.md). Let $U$ count squares in no prism.

[PrismLimit.lean](../lean/Conway99/PrismLimit.lean) proves the following in `Conway99.Cells`.

* `prism_limit` gives $P\le851$. The [square defects argument](square_defects.md) strengthens this to $P\le850$.
* `covered_moment` gives $7B+24P\ge22176$ if every ordered diagonal has a prism direction.
* `covered_iff` identifies that condition with $U=0$. In this case `covered_limit` gives $P\le849$ and $g\le52$.

The bound of 851 was already reported by [Yongxian Zhang](https://github.com/mxym/math/tree/main/research/conway-99-involution/uncovered-squares). The cells, their vectors and the triple to count come from [his covered-root argument](https://github.com/mxym/math/blob/main/research/conway-99-involution/uncovered-squares/covered-root/Theorem.md). His local bound applies to a single covered root. Here we use coverage at every root, justified at $P=852$ by `covered_endpoint`. We use involutions on the vertices of the cells to obtain a different local inequality, with a separate sum-of-squares argument for one diagram. All the finite checks run in Lean.

## Labels at a vertex

Assume $U=0$. At a fixed vertex $x$, label its neighbors by seven axes, with two signs on each axis for the two other vertices of a triangle on $x$. Label every nonneighbor $y$ of $x$ by its two common neighbors with $x$. Each pair of signed distinct axes labels one point. The four choices of signs for axes $a,b$ make a cell $C_{ab}$.

An edge in a cell reversing one sign gives a prism direction, and conversely. Every point has at least one such edge. If a point has two, the opposite-corner argument in [Prism moments](prism_moments.md) gives all four edges. Otherwise the cell has two parallel edges, and we draw the arc $a\to b$ when they preserve the signed $a$ and reverse $b$. Call the four points in each such cell active. Write $D$ for the number of arcs. There are $4D$ active points, exactly those with a single prism direction.

Every active $y$ in an arc $a\to b$ has three neighbors sharing an axis with it.

* $I(y)$ is its internal partner.
* $R(y)$ lies in $k\to b$ with $k\ne a$ and shares its signed $b$.
* $Q(y)$ lies in $a\to d$ with $d\ne b$ and has the opposite sign on $a$.

These maps are involutions. The signed parent gives a unique triangle partner, and the opposite parent gives a unique second common neighbor. This forces the listed contacts and excludes edges between cells using an axis in opposite roles. Furthermore $Q(I(y))=I(Q(y))$. To see this, regard the signed $a$ parent as the root. The pair $y,I(y)$ now gives a sign flip in a cell at that root. The parallel flip there gives the edge between their two $Q$ partners. This is where coverage at other roots enters. See [ParallelFlips.lean](../lean/Conway99/ParallelFlips.lean) and [CellRouting.lean](../lean/Conway99/CellRouting.lean).

## Counting contacts

Let $S_e$ consist of $x$, the four parents and the four points of cell $e$. Put
$$
v_e=(A-3I)\mathbf1_{S_e}-\mathbf1 .
$$
Here $A$ is adjacency and $I$ in the matrix formula is the identity. The vector vanishes on the closed neighborhood of $x$. At $y$ in another cell $f$ its value is the number of neighbors of $y$ in $C_e$, less one if $e,f$ are disjoint as axis pairs. On its own cell an arc vector equals $-1$. The adjacency equation gives
$$
\langle v_e,v_f\rangle=-7\sum_{y\in C_e}v_f(y).
$$
In particular each arc vector has norm squared 28. Write $F_d$ for the union of the cells ending at $d$ and $n_d$ for the indegree. The sum of their vectors vanishes on $F_d$ because every point there has precisely the two neighbors $I,R$ in $F_d$. The Gram identity makes its squared norm zero, so it vanishes everywhere. Consequently for $y\in C_{ab}$ with $d\notin\{a,b\}$ the number of neighbors in $F_d$ equals
$$
n_d-[a\to d]-[b\to d].
$$

Write $b(y)$ for the number of $z$ with $(x,y,z)$ counted by $B$. Suppose a set $S$ of active points uses neither axis of $y$, is closed under $I$, and $R(S)\subseteq T$. If $(x,y,z)$ fails to qualify for $z\in S$, then at least one of $yz,I(y)z,R(y)z,yI(z),yR(z)$ is an edge. Indeed the four signed parents lie on distinct axes, so the remaining obstructions come from adjacency or a triangle partner at $y$ or $z$. With $h_S(y)=|N(y)\cap S|$ this gives
$$
|S|\le b(y)+2h_S(y)+h_S(I(y))+h_S(R(y))+h_T(y).
$$
One may restrict $b(y)$ here to $z\in S$.

Use $a,b,k,d$ as in the list of contacts. Take $T=F_d$ and omit from it the cells starting at $a,b$ to obtain $S$. Write $m=n_d-1-[b\to d]$. Then $|S|=4m$, $h_T(y)=m$, and both $y$ and $I(y)$ have at most $m-1$ contacts with $S$ because their $Q$ partners belong to the omitted cell. The $R$ partner has at most $n_d-[k\to d]-[b\to d]$ contacts if $k\ne d$, and none if $k=d$. Thus [SectorCount.lean](../lean/Conway99/SectorCount.lean) gives
$$
b(y)\ge p(y)=
\begin{cases}
3 & k=d,\\
\max(0,3+[b\to d]+[k\to d]-n_d) & k\ne d.
\end{cases}
$$

## The seven axes

For $y$ with head $b$ and $Q(y)$ with head $d$, put $w(b,d)=4+\operatorname{sgn}(n_b-n_d)$. We charge $w(b,d)p(y)$ at $y$. Because the contributing $z$ in the sector all have head $d$, we can weight pairs by these same rates. After extending the sum to all active pairs, reversing pairs shows that the total charge is at most $4\sum b(y)$, since $w(b,d)+w(d,b)=8$. The formal proof in [SectorWeights.lean](../lean/Conway99/SectorWeights.lean) also allows for the loss of the parallel flip when other vertices have uncovered squares.

The target at the root is $6(D-14)\le4\sum b(y)$ over active points. It suffices to consider $D\ge15$. No indegree or outdegree equals one by the $R,Q$ pairings. A head of indegree two gets eight points via $Q$, each supplying $p(y)\ge1$. With two such heads the charge is at least 48. With just one the other head at each of these eight points has indegree at least three, so the charge is at least 40. This covers $D\le20$ whenever an indegree is two.

For the remaining diagrams, sort by decreasing indegree, breaking ties by maximizing the incoming adjacency table lexicographically in the order specified in [DiagramOrder.lean](../lean/Conway99/DiagramOrder.lean). The enumerator uses only a necessary test for this last condition, so it may retain isomorphic copies. Including the additional cases for the [stronger grid trade](grid_trade.md), it considers 99 degree sequences and 1,855 labelled diagrams. For each diagram with $D\ge15$ except the cyclic case below we certify integers $\lambda_{ab},u_{abk},w_{abd}$ such that
$$
2\sum_{a\to b}\lambda_{ab}\ge3(D-14),\qquad
\lambda_{ab}+u_{abk}+w_{abd}\le w(b,d)p(y)+u_{kba}+w_{adb}
$$
for every allowed $a,b,k,d$. Summing cancels the $u,w$ terms by the two involutions. Each arc occurs four times. Hence $\sum w(b,d)p(y)\ge6(D-14)$.

The sparse certificate stores repetitions of $112a+16b+t$, with $t=0,1$ giving the positive and negative contributions to $\lambda$, $t=2+k$ giving $u$ and $t=9+d$ giving $w$. [axis_costs.py](../experiments/axis_costs.py) finds these entries by integer optimization. The proof in [AxisBound.lean](../lean/Conway99/AxisBound.lean) depends on the kernel calculations in [DegreeCertificates.lean](../lean/Conway99/DegreeCertificates.lean), including coverage and the inequalities. The optimizer is outside the proof. To regenerate from the Conway directory run `uv run --with scipy python experiments/axis_costs.py --write`.

## The cyclic case

Here $D=18$. Each of $4,5,6$ points to all of $0,1,2,3$, and $1,3,2$ point to zero and form the directed cycle in that order. Write $(i,j,k)$ for any rotation of $(1,3,2)$. Put $X_i=C_{i0}$, $Y_i=C_{ij}$, $v_i=v_{i0}$, $X=\bigcup X_i$ and $Z=F_0\setminus X$. Both $X,Z$ have size 12.

The map $Q$ swaps $X_i$ and $Y_i$, so $v_{ij}$ takes value one on $X_i$. The Gram identity gives $\|v_i+v_{ij}\|^2=0$. Hence $v_i=-v_{ij}$ everywhere. In particular $v_i$ vanishes on $X_j$ by the opposite-role rule. This makes $v_i$ orthogonal to $v_j$, so $v_j$ sums to zero on $X_i$. Its entries there are nonnegative, so they all vanish. The same opposite-role rule gives $v_k=0$ on $Y_i$ by using $v_k=-v_{ki}$.

Set $a=v_1+v_3+v_2$. Then $\sum a(y)^2=84$. It equals $-1$ on $X$ and $1$ on all $Y_i$. No $R$ edge joins two points of $X$ by the vanishing just proved. Thus $R$ swaps $X$ and $Z$, and $a=1$ on $Z$ as well.

For $y$ outside $Z$ let $c(y)$ count the triples $(x,y,z)$ with $z\in Z$ that contribute to $B$. Set $c(y)=0$ on $Z$. On $F_j$ put $t=v_k$ and $r(y)=[R(y)\in Y_i]$. We claim
$$
4c(R(y))+a(y)^2\ \ge\ 5r(y)+[y\in Y_i]+t(y).
$$
This holds on $Y_i$ since $a=1$, $t=r=0$. Elsewhere on $F_j$ we have $a=t-r$ by the opposite-role rule and $v_i=-v_{ij}$. If $r=0$ use $t^2\ge t$. If $r=1$, apply the contact bound at $R(y)\in Y_i$ with $S=Z,T=X$. Every point in $Y_i$ has four contacts with $F_0$, two each with $X$ and $Z$, by the formulas for the vectors. The point $y$ has four contacts with $F_0$ and $2+a(y)$ with $X$, hence $2-a(y)$ with $Z$. Thus $c(R(y))\ge2+a(y)=1+t(y)$. The claim now follows from $t(t+1)\ge0$.

Summing over $F_j$ gives at least 24 because the sum of $v_k$ there vanishes by the Gram identity and the vanishing vector sum at head $j$. The head zero supplies another 24 from $a^2$. Therefore $4\sum c(y)+84\ge96$, with the sum over active points. Reversing $y,z$ supplies a disjoint second set of triples, so $\sum b(y)\ge6$. See [CycleBound.lean](../lean/Conway99/CycleBound.lean).

## Returning to the graph

At each $x$ the sum of prism directions over $y$ equals $168-4D$. The weighted bound implies $8(D-14)\le7\sum b(y)$ because $b(y)\ge0$. Sum $8(D-14)\le7\sum b(y)$ over all 99 roots and use the count of twelve ordered diagonals per prism. This gives `covered_moment`. At $P=852$, [ExceptionalSquares.lean](../lean/Conway99/ExceptionalSquares.lean) gives $U=0$ and $B\le144$, contradicting the moment inequality. Together with `prism_endpoint` this proves `prism_limit`. Under $U=0$, the relation $P=693+3g$ gives the stated covered bounds.

From the repository root, `lake build +Conway99.PrismLimit` builds the proof. The public declarations can be checked with `#print axioms Conway99.Cells.prism_limit` and the corresponding commands for `covered_limit` and `covered_moment`.
