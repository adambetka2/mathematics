# Square defects

The target stays [Conway's question 2](https://oeis.org/A248380/a248380.pdf) and `Conway99Problem` as in [Adjacency rigidity](adjacency_rigidity.md). Existence is undecided here. For every finite graph `G` with `G.IsSRGWith 99 14 1 2`, [SquareDefects.lean](../lean/Conway99/SquareDefects.lean) gives these necessary conditions in the namespace `Conway99.Cells`.

* `defect_moment` gives $133056+432g\le 8B+192U+180P$.
* `defect_trade` gives $1260P\le1064448+144g$.
* `prism_bound` gives $P\le850$. The [grid trade](grid_trade.md) strengthens this to $P\le849$.

Here $P$ counts unordered pairs of disjoint triangles joined by three edges, $g$ counts induced three-by-three rook grids, $U$ counts squares contained in no prism, and $B$ counts ordered bare triples, as in [Prism moments](prism_moments.md). The argument extends [Counting prisms by axes](axis_counts.md), which gives the background and credits for the covered case. No automorphism or global coverage hypothesis is used.

## The local loss

At each vertex $x$, let $r_x$ count the diagonals from $x$ with no prism direction. Let $s_x$ count those with two directions that do not lie in a grid. Call their signs $+1$ and $-1$ respectively, with sign zero otherwise. The sign is the same at every corner of a square by `sign_square`. A diagonal of negative sign has an opposite corner of positive sign in its cell. Here the opposite corner means reversing both parent signs in the labelling around $x$. To see this, if the opposite has a direction, `closes_triple` puts the first diagonal in a grid. Conversely a diagonal with two directions opposite one with none is negative.

The set `loose` consists of the positive diagonals left over after pairing each negative one with its opposite. Its size $o_x=r_x-s_x$ equals the sum of signs at $x$. A point with no direction is loose precisely when at most one edge reversing a sign is present in its cell. Thus $o_x$ cannot be one. Call a cell with exactly one such edge a single. Write $a\to j$ if this edge preserves the signed parent $a$ and reverses axis $j$. Each single accounts for two loose diagonals. These facts are in [LooseCorners.lean](../lean/Conway99/LooseCorners.lean), [LooseCells.lean](../lean/Conway99/LooseCells.lean) and [SingleCells.lean](../lean/Conway99/SingleCells.lean).

A root $x$ is good if $r_x=0$. Let $B_x$ count the bare triples starting at $x$, and $K_x$ be the sum of `coveredTriples` from $x$. At a good root we have the active cells and maps $I,Q,R$ of the axis count. Let $D$ be the number of active cells and $E_x$ the number of active points $y$ with $QI(y)\ne IQ(y)$. The sector proof loses at most one at each such point, since it used $QI(y)$ only to subtract one contact. Its weight is at most five. In particular [SectorWeights.lean](../lean/Conway99/SectorWeights.lean) gives
$$
6D\le84+5E_x+4B_x .
$$
The sum of directions at $x$ is $168-4D\le84+K_x$. Thus $84\le 8B_x+3K_x+10E_x$. At other roots put $E_x=0$ and allow the entire 84 as a loss.

## Counting the loss at neighbors

At a root $a$, let $F_a(x)$ be twice the number of singles starting at the signed parent $x$ if that number is at least two, and zero otherwise.

For good $x$ and a point $y$ counted by $E_x$, take $a$ to be its signed parent on its tail axis. Viewed at $a$, the parents $y,I(y)$ form one axis. Their cell with the axis of $x$ has an edge preserving $x$, by the adjacent parents at the head of the original cell. The parallel edge is absent since it would join $Q(y),QI(y)$ and force $QI(y)=IQ(y)$. Both diagonals on the existing edge have just one direction because the original two squares had just one. So this is a single at $a$ starting at $x$. There is another such single. Indeed $QIQ(y)$ has the same signed parent and also fails commutation, but belongs to a different $I$ pair. At most two points map to each single, whence $E_x\le\sum_a F_a(x)$. See [FaultPairs.lean](../lean/Conway99/FaultPairs.lean) and [FaultTransfer.lean](../lean/Conway99/FaultTransfer.lean).

A second count $C_a(x)$ at $a$ uses the axis $j$ of $x$. If at least two singles end at $j$, assign their number to each sign of $j$. If exactly one ends at $j$ and singles start at just one sign on $j$, assign two to that sign. All other contributions are zero. Both $F_a,C_a$ vanish away from neighbors of $a$.

Set $L_x=4$ for $(r_x,s_x)=(1,1)$, $L_x=2$ for $(2,0)$ and $L_x=0$ otherwise. We claim $L_x\le\sum_a C_a(x)$.

* In the first case let $a,b$ be the two parents of the unique positive point $y$. Write $A,B$ for their respective partners in the neighborhood of $x$. The opposite point with parents $A,B$ is negative. At $a$ the square through $x,y$ is loose. Indeed a negative square through $aA$ would give a positive square through $Ax$ by taking the opposite at $A$, which is impossible. The single containing the loose point ends at the axis of $x$, since another positive square through $ax$ is excluded.
* There is also a positive square through $aA$. Take the opposite at $A$ of the negative square. Its two parents at $A$ are $a$ and the point with parents $A,b$ at $x$. At $a$ the parents of this positive square are $A,w$ with $w\ne y$, since $w$ sees that point with parents $A,b$ and $y$ does not. This square is loose too, because a negative through $ax$ would again force a positive through $xA$. Its cell must be a single starting at $x$, as a positive with parents $x,w$ is impossible. No single can start at $A$ here, since that would give two positives through $ax$. Hence $C_a(x)\ge2$, and the same argument applies at $b$.
* In the second case the two positive points $y,z$ are in a single and share one signed parent $a$. They are distinct and nonadjacent. Viewed from $a$ the squares are loose as before, and the axes of $y,z$ are distinct. These are the only positives through $ax$. They therefore give two different singles ending at the axis of $x$, so $C_a(x)\ge2$.

See [CornerCharges.lean](../lean/Conway99/CornerCharges.lean) and [CornerTransfer.lean](../lean/Conway99/CornerTransfer.lean).

## Summation

At $a$ let $H$ count the singles. Each of $\sum_x F_a(x)$ and $\sum_x C_a(x)$ is at most $2H\le o_a$. Both vanish for $H\le1$. If $H=2$ and the first is positive, the two singles have the same starting parent and different ending axes, so the second vanishes. Using $o_a\ne1$, [CellCharges.lean](../lean/Conway99/CellCharges.lean) obtains
$$
84[r_a>0]+10\sum_x F_a(x)+9\sum_x C_a(x)
\le33o_a+48s_a+9L_a .
$$
For $o_a\ge6$ the two separate bounds suffice, since $84+19o_a\le33o_a$. For smaller values the cases above apply.

Sum over $a$ and cancel the $L$ terms using the lower bound on $C$. The local loss is at most $33\sum o_a+48\sum s_a=192U-15\sum o_a$. The identities $\sum K_x=36g$ and $\sum o_x=8316+36g-12P$ now give `defect_moment`. Combining this with `double_bound` gives `defect_trade`. At $P\ge851$ the trade forces $g\ge55$, while `prism_grid_bound` forces $g\le54$.

From the repository root, run `lake build +Conway99.SquareDefects`. Check the dependencies with `#print axioms Conway99.Cells.prism_bound` and the corresponding commands for `defect_moment` and `defect_trade`.
