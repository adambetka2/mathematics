# A gauge example where pressure counts stationary sectors

[Shifted boundary theorem](shift.md) · [Finite checks](../../../ym/experiments/shifted_wilson.py) · [Output](../../../ym/data/shifted-wilson.txt)

This is a paper calculation for the four-dimensional $\mathbb Z/2$ Wilson model. It tests the distinction between two sufficient criteria. Its gauge group has no simple Lie algebra and the calculation supplies no continuum fields.

Write $L$ for the number of links on each side, $V=L^4$, and use independent fair signs on the $4V$ links. A negative plaquette costs $2\beta$. Let $Z_h$ close the time circle at a spatial displacement $h$ in the first direction, $Z=Z_0$. For any fixed $\beta_0>\frac12\log 256$ there are constants $c,C>0$ such that for all large even $L$, uniformly in $\beta\ge\beta_0$ and all integer $h$,

$$
\begin{aligned}
0&\le 2(1-Z_h/Z)\le C L^4 e^{-cL},\\
81\log Z(L)-\log Z(3L)&=240\log 2+O(L^4 e^{-cL}).
\end{aligned}
$$

The second expression stays far above the calibration threshold $0.00151$. The first even vanishes as the cutoff is removed at each fixed physical period. Products of independent systems multiply the partition ratios and add their pressure expressions. Thus adjoining this factor preserves a successful shifted test, including its exponent. It spoils small pressure when the other factor has nonnegative pressure. This last assertion concerns a product model.

## Flat links and the volume-independent factor

Use cellular cochains over $\mathbb F_2$. Negative plaquettes form the coboundary of a link assignment. The flat assignments have dimension $V-1+4=V+3$. Indeed, lift the links to the universal cover. Flatness makes the integrated potential path independent, up to its additive constant. The potential increments along the four period generators are arbitrary bits. One obtains every choice by specifying a potential on a fundamental domain and extending it by the increments. The periods are $Le_1,Le_2,Le_3,Le_4\pm h e_1$, with the sign set by the convention for the gluing.

Every attainable curvature therefore has exactly $2^{V+3}$ preimages. For $x=e^{-2\beta}$,

$$
Z_h=2^{-3V+3} B_h(x),\qquad
B_h(x)=\sum_{F\ \mathrm{exact}}x^{|F|}.
$$

The factor $2^3$ is the source of the full constant in the pressure comparison. The shift leaves it unchanged.

## Why the local terms cancel

First sum over all **closed** curvature sets, writing this polynomial as $A_h(z)$. Join two distinct faces if they belong to the same unit three-cube. The maximum degree is at most 20. Every connected component of a closed set is closed since faces of any one cube belong to a single component. Thus $A_h$ is a gas of connected nonempty closed sets. Two components can coexist precisely when they are disjoint and nonadjacent.

There are at most $80^{m-1}$ connected face sets of size $m$ containing a given face. Explore a rooted spanning tree in a fixed order. The plane tree has at most $4^{m-1}$ possible shapes and each tree edge at most 20 choices. This overcounts even before imposing closure.

For an allowed face set $U$ write $A(U)$ for the closed sum restricted to $U$. Closure is always checked on the original cubes. For $v\in U$, delete the component of $v$ to obtain

$$
\frac{A(U)}{A(U\setminus\{v\})}=1+
 \sum_{v\in P\subset U} z^{|P|}
  \frac{A(U\setminus N[P])}{A(U\setminus\{v\})}.
$$

Here $P$ runs over connected closed sets and $N[P]$ includes all neighbors. For $|z|\le r=1/256$ every deletion ratio on the left differs from one by at most $\delta=1/40$. Induct on $|U|$, starting from $A(\varnothing)=1$. Telescope the ratio on the right through at most $21|P|$ inverse deletion ratios on smaller sets. With $q=r/(1-\delta)^{21}$ the total error is at most $q/(1-80q)<0.0142<\delta$. This proves nonvanishing as well. Summing the analytic logarithms starting from zero gives $|\log A_h(z)|\le 6V/39$.

Put $k=\lfloor(L-3)/2\rfloor$. For $1\le j\le k$ the coefficient of $z^j$ in $V^{-1}\log A_h(z)$ is independent of the shift and agrees with the coefficient on any larger torus. Here are details of locality.

* Assign a separate formal variable to each face. A monomial in the logarithm with disconnected support has zero coefficient. Setting all other variables to zero factors the restricted polynomial across components and turns the logarithm into a sum.
* Root each remaining degree-$j$ monomial at each face in its support and divide by the number of such faces. From a root all support faces are within $j-1$ adjacency steps. Each step changes the chosen base point by at most one in each coordinate. The lifted neighborhood, including the cubes required for closure, fits in a coordinate box of radius $k+1$. Every nonzero period vector has sup norm at least $L$ and $2(k+1)<L$. Hence the rooted data and all monomials on the support are exactly those of the infinite grid.
* There are $V$ choices of root position per orientation. Dividing by $V$ removes this multiplicity, including when a face variable occurs with a power greater than one.

Cauchy's coefficient bound on the disk of radius $r$ now bounds the difference of the two log densities by
$\frac{12}{39}(256x)^{k+1}/(1-256x)$.

## Returning to exact curvature

Every closed component of at most $k$ faces lifts to a finite closed set in $\mathbb Z^4$ by the same neighborhood argument. Such a set is a coboundary of finitely supported links. To see this, integrate its time-space plaquette values from time $-\infty$ in temporal gauge. Cube closure then gives the spatial plaquettes, by induction in time. Beyond the support the spatial potential is a finitely supported closed 1-cochain on $\mathbb Z^3$. It has a potential constant outside a box by path independence and connectedness of the exterior. Set this constant to zero. Subtract the gradient of this potential multiplied by a step in time, so that both tails vanish. Projecting the resulting finite cochain to the torus by summing over lifts commutes with the coboundary.

A closed set that fails exactness must therefore contain a component of size $>k$. Under the positive closed-set law, deleting any specified component bounds its probability by $x^{|P|}$. Summing gives

$$
0\le 1-B_h(x)/A_h(x)\le 6Vx(80x)^k/(1-80x).
$$

For large $L$ this is below $1/2$, so passing to logarithms costs at most twice this error. For two shifts on the same volume we have proved

$$
|\log Z-\log Z_h|\le 6V
\left[\frac{2(256x)^{k+1}}{39(1-256x)}
+\frac{4x(80x)^k}{1-80x}\right].
$$

For $L,3L$ compare per-volume logs as above, separating the flat factor. The same bracket bounds the errors per face on the two grids together. This gives the claimed pressure limit. Positivity and the square-difference formula imply $0<Z_h/Z\le1$, and $1-e^{-u}\le u$ gives the claimed shift estimate.

## Checks and limitations

Run `uv run python -B ym/experiments/shifted_wilson.py`. The script checks the ranks of the cubical coboundaries at all shifts for sides 2 through 6, enumerates every distinct curvature on three short rectangular tori with rational weights, and verifies the normalization separately by integrating all vertical links. It tests the reflected-word calculation with three doublings. Long slabs use the projection off the invariant subspace before taking powers to avoid subtracting two almost equal rows. The displayed exponential bounds are evaluations of the paper bound, not simulations on the large boxes.

The step that uses a finite group is substantial. Typical small continuous plaquette deviations are present throughout a weakly coupled Lie-group configuration. A dilute expansion over the support of nonidentity plaquettes has no such starting point there.
