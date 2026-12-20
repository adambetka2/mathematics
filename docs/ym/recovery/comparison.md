# A uniform comparison for four-dimensional Wilson fields

[Overview](../recovery.md) · [Spectral consequences](packets.md) · [Arbitrary local probes](local.md)

**Pencil-and-paper proof for review.** We work on the periodic cubic lattice $\Lambda=(\mathbb Z/n)^4$ with $n$ even, $V=n^4$, and positive coordinate orientations. On each edge take a unit quaternion, with product Haar probability $\sigma$. Each unoriented elementary square occurs once. Write

$$
w_p=\beta(1-\operatorname{Re}U_p)=\tfrac12\beta |U_p-1|^2,\qquad
d\nu_\beta=Z_\beta^{-1}\exp\left(-\sum_p w_p\right)d\sigma.
$$

This is [the repository's Wilson law](../../../ym/lean/ym_mass_gap/lattice/wilson4_d.lean#L518) with the constant term subtracted from the exponent. The comparison below uses the finite integral directly. We never assume a spectral gap or decay of correlations.

Let $d$ denote the real edge-to-face coboundary, with a copy for each of the three colors. Write $P$ for orthogonal projection onto $\operatorname{ran}d$ on the torus. The Gaussian comparison field $G$ is standard on that subspace, with ambient covariance $P$.

## Claim

Put
$$
L_0=\beta^{1/6}(\log\beta)^{1/3},\qquad
\eta=\frac{\log\beta}{L_0}=\frac{L_0^2}{\sqrt\beta}.
$$

For all sufficiently large $\beta$ and even $n\ge 4L_0$, there is a coupling of the Wilson field in a specified boxwise tree gauge and $G$ such that
$$
\frac1V\sum_p \mathbb E\left|
\sqrt\beta\,(U_p-1)-(0,G_p)\right|^2 \le C\eta . \tag{1}
$$
The zero coordinate is the scalar quaternion component. Here and below $C$ denotes a finite numerical constant which may change between lines. We also obtain
$$
\mathbb E_{\nu_\beta}\exp(w_p/8)\le C . \tag{2}
$$

The norm in (1) is a mean per site. The bound is uniform in total volume. Both the gauge and the joint coupling can break translation invariance. When testing gauge invariants we average over a common translation, using the translation invariance of each original law separately.

## 1. Cutting the torus

Partition each axis into consecutive intervals with $L$ to $2L$ vertices, rounding $L$ to an integer, $2\le L\le n/2$. Such a partition is obtained by dividing as evenly as possible among $\lfloor n/L\rfloor$ intervals. The product gives open rectangular tiles. At most $CV/L$ edges or plaquettes are cut, and at most $CV/L$ internal edges have an endpoint on a tile boundary. A cut face uses only cut edges and these boundary edges.

In each tile choose a rooted spanning tree. For (1) we use paths from the lower corner, increasing the coordinates in a fixed order. Trivialize the tree by multiplying by the path holonomies at the endpoints of every edge, including the cut edges. Conditional on the original tree links, all other links under product Haar remain independent Haar by bi-invariance. The action is unchanged. We can integrate out the tree links exactly.

For an internal edge $e$ let $A_e=\sqrt\beta\log U_e$ in the principal exponential chart after this change of gauge. Take $A_e=0$ on the tree. The exceptional antipode has measure zero. Put $Y=d_{\rm int} A$ using only internal faces. For every tile, the linear map from the off-tree variables to its space of exact real two-forms is an isomorphism. Indeed any potential can have its tree values gauged to zero by subtracting a gradient, and a curl-free potential on the rectangle is a gradient, by commuting coordinate steps. This argument also holds for three colors.

We use the following more general tree parameter for [the local comparison](local.md). Suppose the path around every fundamental cycle can be reduced to the empty word by at most $M$ swaps of neighboring perpendicular steps across faces, with backtracks free. We take $M\ge1$. For the ordered tree $M\le C L$ since one moves the last step back through later coordinates. Each swap changes the path product by at most the chord length of the corresponding face. Left and right multiplication are orthogonal. Since the principal angle is at most $\pi/2$ times the chord length,
$$
|A_e|\le C\sum_{p\in S_e}\sqrt{w_p},
\qquad
|A_e^{\rm lin}|\le\sum_{p\in S_e}|Y_p|,\qquad \#S_e\le M . \tag{3}
$$
The second bound is for the linear inverse of the tree curl. It uses the same swaps with additive increments. Repeated faces count with multiplicity. For the linear inverse under a standard Gaussian curl, each component consequently has standard deviation at most $M$.

A separate bound which holds for all angles is
$$
\left|\sqrt\beta (U_p-1)-(0,Y_p)\right|
 \le \frac{1}{2\sqrt\beta}\left(\sum_{e\in p}|A_e|\right)^2 . \tag{4}
$$
Apply the fundamental theorem of calculus twice to the ordered product of $\exp(\pm t A_e/\sqrt\beta)$ for $0\le t\le1$. Unit factors have norm one and the first derivative at zero is the signed sum. No logarithm of a product is expanded.

## 2. A preliminary moment bound

We need to control atypical fields before comparing to a Gaussian. Here is the full reflection argument used for that purpose. Compare the [classical chessboard estimate](https://www.math.ucla.edu/~biskup/PDFs/private/2008-2010/Biskup-LNM08.pdf#page=49).

In a single unit four-cube mark one chosen face, with factor $f=\exp(w_p/8)$. Propagate the mark by reflecting the cube successively through its facets. Alternating orientation in each coordinate is consistent on an even torus. For a set $S$ of marked cubes let $J(S)$ be the expectation of the product of their factors. Cut at any pair of opposite site hyperplanes. Conditional on the tangential links in those planes, the two open halves are independent reflected copies. No plaquette couples their interiors. The directions of reflected links are handled by inversion, which preserves Haar measure, and the real trace is unchanged by face reversal. Cauchy–Schwarz gives
$$
J(S)^2\le J(S_+)J(S_-)
$$
where $S_\pm$ duplicates the marks of its half by reflection. Factors on the shared planes are functions of the conditioned links and may be included on either side as specified by their cubes.

Maximize $J(S)^{1/\# S}$ over nonempty sets. Since $\# S_++\# S_-=2\#S$, each nonempty duplication of a maximizer is again a maximizer. Starting at a marked cube, duplicate a run along one coordinate at its endpoint. The run grows to at least twice its length until half the period is reached, when a doubled half fills the line. Apply the same procedure to runs of full lines, planes and slabs. Thus the full set is a maximizer. A face belongs to at most four unit four-cubes. Consequently
$$
\mathbb E e^{w_p/8}\le \left(Z_{\beta/2}/Z_\beta\right)^{1/V}. \tag{5}
$$
Restricting all links to angles at most $\beta^{-1/2}$ gives $Z_\beta\ge e^{-CV\log\beta}$ for $\beta\ge 2$. Also $Z_{\beta/2}\le1$. Integrating the tail bound $\min(1,\beta^C e^{-u/8})$ gives
$$
\|w_p\|_{L^j}\le C_j\log\beta\qquad(j\ge1). \tag{6}
$$
The stronger estimate (2) will follow without assuming it in this step.

## 3. Comparing normalization constants

Let $k$ count the internal off-tree edges. Define the Gaussian integral
$$
Z_*(\beta)=
(c_H\beta^{-3/2})^k \int_{\mathbb R^{3k}}\exp(-\|d_{\rm int}A\|^2/2)\,dA.
$$
Here $c_H=1/(2\pi^2)$ is the normalized Haar density at zero in unit-quaternion exponential coordinates. In the actual integral the extra density at an edge is $j(z)=(\sin |z|/|z|)^2$ for $z=A_e/\sqrt\beta$ with $|z|<\pi$. Thus $j\le1$ and $\log j(z)\ge-C|z|^2$ for $|z|\le1$. The normalized Gaussian measure $\gamma$ in this integral has standard Gaussian curl on the internal exact subspace. We retain independent Haar variables on cut edges.

Let $H_\beta$ be the relative entropy of the full gauge-fixed Wilson law in these coordinates with respect to $\gamma$ times cut-edge Haar. Compute its density ratio directly. With $W_p=\sqrt\beta(U_p-1)$, dropping the nonpositive log Jacobians and cut action gives
$$
0\le H_\beta\le \log Z_*(\beta)-\log Z_\beta+
 \frac12\sum_{p\ {\rm internal}}\mathbb E_{\nu_\beta}
 (|Y_p|^2-|W_p|^2). \tag{7}
$$
All expectations exist in finite volume, including the logarithmic Jacobian at the edge of the chart. If $\|w_p\|_{L^2}\le C B$ uniformly with $B\ge1$, (3) and (4) give
$$
\|A_e\|_4\le C M\sqrt B,\quad
\|Y_p-W_p\|_2\le C M^2 B/\sqrt\beta,\quad
\|W_p\|_2\le C\sqrt B .
$$
We identify $Y_p$ with $(0,Y_p)$ in differences. Hence
$$
H_\beta\le\log Z_*-\log Z_\beta+
 CV\left(M^2 B^{3/2}/\sqrt\beta+M^4 B^2/\beta\right). \tag{8}
$$

For the reverse comparison we give the Gaussian reference slightly less freedom near the cuts. Work independently on each tile. In its standard Gaussian curl space split off the span of the linear coordinates of all boundary $A_e$. The dimension $b$ of this span is at most $C L^3$. Restrict its standard Gaussian vector to a ball of radius $c/M$ with a sufficiently small absolute $c$. By (3) this enforces $|A_e|\le1$ on boundary edges. For $b>0$ the Gaussian probability is at least $(c'/(M\sqrt b))^b$, by inscribing a coordinate cube. If $b=0$ there is no restriction.

Condition the remaining independent orthogonal Gaussian on all other $|A_e|\le\sqrt\beta$ (including the fixed contribution). This costs at most a factor two per tile whenever $M^2\log(2L)\ll\beta$. In fact each scalar coordinate has conditional Gaussian variance at most $M^2$, bounded mean and there are at most $C L^4$ coordinates. A union bound proves the assertion. Under these restrictions all fixed moments of $Y_p$ remain bounded and $\mathbb E|A_e|^j\le C_j M^j$. This follows first conditionally on the small vector and then by dividing by a probability at least $1/2$. We restrict the cut links independently to angles at most $\beta^{-1/2}$.

Every cut face now has action cost at most a constant. On the internal faces apply (4) in the reverse direction, estimating the expected action difference using the moments just obtained. The Jacobian penalty is bounded by $CVM^2/\beta$. Jensen's inequality applied to the restricted integral yields, under the preceding smallness condition with $M\le C L^2$ and $L\le\beta$,
$$
\log Z_\beta\ge \log Z_* -
CV\left(\frac{\log\beta}{L}+\frac{M^2}{\sqrt\beta}+\frac{M^4}{\beta}\right). \tag{9}
$$
In this bound the boundary small-ball cost is $O((V/L)\log(2L))$ and the cut-link probability costs $O((V/L)\log\beta)$. We used no bound on a determinant depending on the volume. This use of tree gauges and a Gaussian normalizer is related to [Chatterjee's weak-coupling free energy calculation](https://arxiv.org/abs/1602.01222).

## 4. Closing the moment estimate

Use the ordered tree and the **same** tiles of size $L=\lfloor L_0\rfloor$ at both inverse couplings. Apply (8) at $\beta/2$ with $B=\log\beta$ from (6) and use only nonnegativity of the entropy. Apply (9) at $\beta$. The errors per site are bounded since $L^2(\log\beta)^{3/2}/\sqrt\beta$ tends to zero. The normalizer difference is exactly $(3k/2)\log 2$. Thus $\log(Z_{\beta/2}/Z_\beta)\le CV$. Equation (5) now proves (2). In particular we may take $B=1$ up to an absolute constant for all the trees, since the norms of the plaquette chords are gauge invariant.

Combining (8) and (9) for any of the trees above, with $M^2\le\sqrt\beta$, gives
$$
\frac{H_\beta}{V}\le C\left(\frac{\log\beta}{L}+\frac{M^2}{\sqrt\beta}\right). \tag{10}
$$

## 5. From entropy to a common coupling

Return to $L=\lfloor L_0\rfloor$, $M\le C L$. By (10), discarding the cut-edge variables and pushing forward to the linear curl gives entropy at most $CV\eta$ relative to the standard Gaussian on the internal exact subspace. [Talagrand's Gaussian transportation inequality](https://perso.math.univ-toulouse.fr/ledoux/files/2024/07/FourTalagrand.pdf#page=23) gives a joint realization of the linear curl and its Gaussian counterpart $G_0$ with
$$
\mathbb E\|Y-G_0\|^2\le 2H_\beta .
$$
The inequality applies in orthonormal coordinates on that subspace. Lift the coupling to the full Wilson sample by its conditional distribution. Extend $G_0$ independently by standard Gaussian variables on the cut faces. Write $P_0$ for the orthogonal projection onto this enlarged subspace.

Every periodic curl restricts to an exact form on each tile, so $P\le P_0$. Their rank difference is at most $C V/L$. For example, each internal real curl is in the image of the periodic curl followed by restriction, since an internal edge potential can be extended by zero. The additional coordinates on cut faces account for at most three times their number. Therefore $G=P G_0$ has covariance $P$, and
$$
\mathbb E\|G-G_0\|^2=\operatorname{tr}(P_0-P)\le C V/L .
$$
On internal faces (4) and (2) give a mean squared Taylor error at most $CL^4/\beta$ per face. On cut faces the squared error costs $O(1)$ per face by (2). Adding the three errors proves (1).

## Scope

All constants above are asymptotic. The argument does not estimate a useful numerical starting coupling. It compares color coordinates in one chosen gauge. Only gauge-invariant implications are used in the other notes. In particular (1) gives absolute errors. It cannot be divided by a correlation tending to zero without controlling that division.
