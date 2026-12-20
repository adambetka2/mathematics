# Reordering the same three rows

[Dimension theorem](../../../results/gromov-42-curved-targets/lean/gromov/curved/reorder/range.lean) · [Earlier row count](overlap.md) · [Scaling test](dilation.md) · [Exact statement](../../../results/gromov-42-curved-targets/lean/gromov/curved/statement.lean)

Set $s=n(n+1)/2$ and $r=q-s>0$. For arbitrary smooth nondegenerate target metrics, [Reorder.range42](../../../results/gromov-42-curved-targets/lean/gromov/curved/reorder/range.lean) proves the simultaneous right inverse in the union
$$
n\le9\quad\text{or}\quad n\le3r+5\quad\text{or}\quad
(n\le4r+3\ \text{and}\ n<3(r+3)).
$$
The new cases are $15\to123$, $18\to175$, $19\to194$ and the three lines $n=3r+6,3r+7,3r+8$ for every $r\ge5$. In this last range the next dimension is the first in which the initial count allows a three-dimensional kernel.

## The same quotient

A putative failure supplies a symbol with kernel dimension $k\ge2$ and $k(r+k)\le n$. For $n<3(r+3)$ this forces $k=2$. Set $m=r+2$. Varying the normal matrix costs at least $2m$ dimensions. All the remaining restrictions on cubic variations are measured by one linear map $P$ with image $W$ of dimension at most $n-2m$ in the new cases.

For a label $i$, let $S_i\subseteq W$ be the image of the changes supported on that normal row. For each triple use [the same pivots, tags and adjugate columns](../../../results/gromov-42-curved-targets/lean/gromov/curved/reorder/columns.lean). Let $L$ be the image under $P$ of the kernel of the bracket response on this triple. Reordering the triple simply permutes the entries. In particular $L$ stays fixed.

If the [pencil test](pencil.md) is blocked for every ordering, [the response calculation](../../../results/gromov-42-curved-targets/lean/gromov/curved/reorder/move.lean) gives three facts.

* $L$ contains the images of every outside row.
* In $W/L$ each pair of the three images spans at least two dimensions. Put each pair last in turn.
* Some two of the three images have nonzero intersection in $W/L$. An interaction on an edge can be produced from either end.

## The count

Suppose a subspace $D$ already lies in every relevant $L$. If all the images in $W/D$ had dimension at most one, the same would hold in $W/L$. Pairwise separation there would make every pair disjoint, contradicting the third fact. Choose a row costing at least two dimensions modulo $D$. Remove it and enlarge $D$ by its image. Every remaining triple treats that row as outside, so we can repeat the argument.

With three rows left, one pair still costs at least two dimensions. [Induction](../../../results/gromov-42-curved-targets/lean/gromov/curved/reorder/cost.lean) gives
$$
\dim W\ \ge\ 2(m-3)+2=2m-4.
$$
Combining the two counts forces $n\ge4m-4=4r+4$. [Exclusion](../../../results/gromov-42-curved-targets/lean/gromov/curved/reorder/exclude.lean) applies the contradiction to both kinds of obstruction.

The [exact reduction](../../../results/gromov-42-curved-targets/lean/gromov/curved/reorder/range.lean) leaves $n\ge10$, $1\le r\le\lfloor(n-6)/3\rfloor$ and either $n\ge4r+4$ or $n\ge3(r+3)$. The earliest remaining case is $10\to56$. The dimension bound concerns generic infinitesimal invertibility. It supplies no prescribed nonlinear metric and no numerical bound on inverse order.
