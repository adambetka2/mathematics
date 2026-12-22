# Coulomb coordinates on a four-dimensional Wilson cube

[Wilson stiffness](shift_logarithm.md) · [Uniform integration](shift_saddle.md) · [Fluctuating walls](shift_walls.md)

Here is a size-independent small-energy chart for the actual group links. The argument follows the small-curvature principle of [Uhlenbeck](https://doi.org/10.1007/BF01491716) and gives the discrete details, including the case with prescribed tangential links. The compact connected matrix group and Wilson action are as in the [box calculation](shift_logarithm.md). Only constants depending on the fixed realization and the aspect ratio occur.

## 1. Norms and projections

Work on a rectangular integer box in four dimensions, with sides between $R$ and $2R$. Norms on sites, bonds and faces use **sums**. For a bond array $a$ write
$$
 \|a\|_H^2=\sum_\mu\left(R^{-2}\|a_\mu\|_2^2+\|\nabla a_\mu\|_2^2\right),
 \qquad
 \|y\|_\partial=\min_{a|_\partial=y}\|a\|_H .
$$
Here $\nabla$ takes every nearest-neighbor difference available on the rectangular grid of parallel bonds, and $\partial$ prescribes all bonds lying in at least one exterior wall. We use $d$ for the cochain differential, with $d\phi(x,y)=\phi(x)-\phi(y)$ and oriented curl on edges. Write $\delta$ for its unweighted adjoint. The subscript $0$ denotes the complex with zero boundary values on tangential cells, in particular $\delta_0 a$ is the divergence at **interior** vertices. The scalar and componentwise estimates used below are
$$
 \|a\|_4+\max_P\|a|_P\|_3\le C\|a\|_H,\qquad
 \|\phi\|_4\le C\|d\phi\|_2
 \quad\text{for zero boundary or mean-zero vertices}.
 \tag{1}
$$
In the first inequality $P$ is any coordinate layer on a component grid. For the $\ell^4$ bound one can reflect to a doubled rectangle, multiply by a cutoff with differences $O(1/R)$ and apply the Euclidean $H^1\to L^4$ inequality to the multilinear interpolant. Vertex power sums and the interpolant integrals are comparable by equivalence of norms on a unit cell. Poincaré removes the lower order term in the vertex assertion. For the trace, compare $|a|^3$ on a layer to its average over layers by summing differences along the normal. This costs $C(R^{-1}\sum |a|^3+\|a\|_4^2\|\nabla a\|_2)$. The same proof works at the ends. Restrictions to any of the sixteen half-side cubes have $H$ norm at most $C\|a\|_H$.

We have
$$
 \|a\|_H\le C(\|da\|_2+\|\delta a\|_2),\qquad
 \|a\|_H\le C(\|da\|_2+\|\delta_0 a\|_2+\|a|_\partial\|_\partial).
 \tag{2}
$$
For the first inequality the full cochain Laplacian on edges is the tensor sum of the longitudinal edge path Laplacian and the three transverse vertex path Laplacians. Their forms are the differences in the definition of $H$, with additional zero ends on the longitudinal grid. For zero wall values in the second inequality the longitudinal ends are reflecting and the three transverse ends are zero. The claims follow by expansion, since different coordinate differences commute and the mixed terms cancel, and by the one-dimensional Poincaré bound on a zero-end axis. For general walls subtract a least $H$ extension. The interior divergence and the curl of that extension are bounded by its $H$ norm.

The orthogonal projection removing interior gradients sends any extension of $y$ to one with $\delta_0 a=0$, keeping $da$ and $y$. It is bounded in $H$ by (2). Denote by $P y$ this projection applied to the least $H$ extension. Define
$$
 \mathcal S_y=P y+\mathcal V,\qquad
 \mathcal V=\{v:v|_\partial=0,\ \delta_0 v=0\}.
$$
Use $\|dv\|_2$ as the Hilbert norm on $\mathcal V$, uniformly equivalent to $H$ there. A face with a free edge has weight one. Thus this norm is the exact flat action Hessian norm.

## 2. A small-energy representative with free boundary

Write $S(U)=\frac12\sum c_p\|I-U_p\|^2$, $1/4\le c_p\le1$. For sufficiently small fixed $\epsilon$, every field with $\sqrt S\le\epsilon$ has a representative $U_e=\exp a_e$ with
$$
 \delta a=0,\qquad \|a\|_H\le C\sqrt S .
 \tag{3}
$$
In particular the constant here does not grow with $R$.

First consider a representative already satisfying $\|a\|_4\ll1$. The smooth face formula and bounded incidence give
$$
 \|da\|_2\le C(\sqrt S+\|a\|_4^2),\qquad
 \sqrt S\le C(\|da\|_2+\|a\|_4^2).
 \tag{4}
$$
In Coulomb gauge, (1)–(2) absorb the last term of the first estimate. To impose the gauge use the group action $U_{xy}\mapsto g_x U_{xy}g_y^{-1}$. Its derivative in log coordinates satisfies
$$
 D(a)\phi=d\phi+E(a)\phi,\qquad
 |(E(a)\phi)_e|\le C |a_e|(|\phi_x|+|\phi_y|),
 \tag{5}
$$
so $\delta D(a)$ on mean-zero vertex directions is invertible into mean-zero data by (1) and coercivity. Given small $\|a\|_4+\|da\|_2$, use the path $\exp(sa)$, $0\le s\le1$. By (4) the action stays small. The set of parameters allowing a Coulomb representative with $\ell^4$ norm below a fixed small radius is open by (5), and closed by compactness of the gauge group and the strict improvement in that radius from (1), (2), (4). It contains zero.

To supply the preliminary representative, assemble the box starting with a unit box and add one layer at a time, keeping aspect ratios bounded. On a unit box a spanning tree and the finitely many loop fillings give the required small logs by the triangle inequality. If (3) holds on the old box, gauge the joining links to identity. Each new tangential link differs in chord distance from its parallel copy in the previous layer by precisely the corresponding vertical face chord. Hence the new array has logs with $\ell^4$ norm at most $C'\sqrt{S_{\rm total}}$, by the old bound and $\ell^4\le\ell^2$. Equation (4) bounds the curl. Apply the preceding continuity argument to the enlarged box. Its final constant in (3) comes from (1), (2), (4) alone and is reset at every layer. In this induction use unit face weights throughout and compare the given weights once at the end. This proves (3).

## 3. Extending a boundary gauge change

We use the following elementary trace extension for compact matrix groups. If $g$ on the exterior vertices has $\|dg\|_{\ell^3(\partial)}=\eta$ sufficiently small in chord differences, then it extends to the full box with
$$
 \|dg\|_{\ell^4}\le C\eta .
 \tag{6}
$$
No smallness of the diameter of the image of $g$ is required.

Here are details. On the boundary use balls for the graph distance, which is comparable to ambient lattice distance there with a fixed factor. For radii $1\le r\lesssim R$ they have cardinality comparable to $r^3$. Their mean oscillation of $g$ is bounded by $C r$ times the average of $f(x)=\sum_{y\sim x}|g_x-g_y|$ on a fixed enlargement. For a coordinate rectangle this follows by averaging over pairs and using coordinate paths. To see the same bound at corners, cover the ball by a bounded number of side-$O(r)$ pieces of incident facets, enlarging within each facet to rectangles with all sides comparable to $r$. For two adjacent rectangles based on a common two-dimensional patch compare both averages to the average on that patch by summing differences along the transverse runs in the facets. Rectangles can be chosen with the same tangential intervals at their junction. For $r$ comparable to the side use whole facets and chains of adjacent facets. This proves the claimed oscillation estimate, which is at most $C\eta$ by Hölder.

For a vertex at depth $k\ge1$ from the boundary average the values of $g$ in the ambient matrix space with weights
$$
 \left(1-\operatorname{dist}(x,z)/(4k)\right)_+,\qquad z\in\partial ,
$$
normalized to sum to one, using ambient lattice distance. The total unnormalized weight is comparable to $k^3$, with constants also valid for $k$ comparable to $R$. By the oscillation estimate the average lies within $C\eta$ of the group. Project by the smooth nearest-point map in a fixed tubular neighborhood. At two adjacent sites of comparable depth the normalized weights differ by at most $C k^{-4}$ each, with union of supports in a boundary ball of radius $Ck$ about a closest boundary site $z_x$. Subtracting the ball mean and using the oscillation estimate bounds the difference of the projections by $C$ times the average of $f$ on a fixed enlarged ball. For a link reaching the actual boundary the same bound at $k=1$ follows by paths of bounded length.

Write $M f$ for the centered maximal average on the boundary. The last bound is at most $C\min(M f(z_x),\eta/k)$. Choose the closest site by perpendicular projection to a nearest facet. At each depth the fibers have bounded multiplicity. Therefore the sum of fourth powers is bounded by
$$
 C\sum_{z\in\partial}\sum_{k\ge1}\min(M f(z),\eta/k)^4
 \le C\eta\sum_{z\in\partial}(M f(z))^3\le C\eta^4 .
$$
The last inequality follows by the disjoint-ball covering proof of weak $(1,1)$ on a doubling space and integration of the distribution bound applied to $f{\bf1}_{f>t/2}$ at level $t/2$. This gives (6).


## 4. Prescribed walls and uniqueness

Suppose now that $U|_\partial=\exp y$ and $\sqrt S+\|y\|_\partial\le\epsilon$ with a smaller fixed constant. By interior transformations alone the field has a representative in $\mathcal S_y$ satisfying
$$
 \|a\|_H\le C(\sqrt S+\|y\|_\partial).
 \tag{7}
$$
In a fixed small $\ell^4$ neighborhood the representative in this slice is unique.

Indeed take (3) and consider the transformation on the boundary needed to restore the original walls. Its chord differences there are bounded by the sum of the two boundary link chords, so (1) gives $\eta\le C(\sqrt S+\|y\|_\partial)$. Apply (6) to restore the walls. The resulting transformation from the original field is the identity on the boundary, and the new array has logs small in $\ell^4$ and curl by (4). The same open and closed argument now uses $\delta_0 D(a)$ on zero-boundary vertices and the path of walls $\exp(sy)$. The second estimate of (2) gives the strict improvement and (7).

For uniqueness let $\exp b_e=g_x\exp a_e\,g_y^{-1}$ for two representatives in the slice with small $\ell^4$ norms. Write $h=g-I$, zero at the boundary. Since $e^b g_y=g_x e^a$,
$$
 dh=(b-a)+\mathcal R,\qquad
 \|\mathcal R\|_2\le C(\|a\|_4+\|b\|_4)(\|b-a\|_2+\|h\|_4).
$$
Use the Taylor difference of $e^b-e^a$ and (1). First $\|b-a\|_2\le C\|dh\|_2$ by absorption. Next pair the equation with $dh$. The first term vanishes by the divergence equations, valid also as matrix equations. Thus $dh=0$ and $g=I$. With free boundary one gets uniqueness up to a common conjugation by multiplying all $g_x$ on the left by a single group element to arrange $\|g-I\|_4\le C\|dg\|_2$. For this choose a vertex value within the fourth mean deviation from the matrix average and use (1) on the mean-zero difference.

## 5. Classical minimizer

Let $s(a)=S(\exp a)$ and $E(y)$ be its group minimum at the given walls. For small fixed $\|y\|_\partial$ every minimizer lies, modulo interior gauge, in the small $H$ ball of $\mathcal S_y$. Indeed $P y$ supplies an upper bound $E\le C\|y\|_\partial^2$ and (7) applies. In a sufficiently small $H$ ball one has
$$
 \|s^{(k)}(a)\|_{H^k\to\mathbb R}\le C_k,\qquad
 \tfrac12\|dv\|_2^2\le s''(a)[v,v]\le2\|dv\|_2^2\quad(v\in\mathcal V).
 \tag{8}
$$
For the first bound write the action as half the squared face chord norm. The linear part of the face map is curl. Terms of order at least two take two inputs in $\ell^4$ and the others in $\ell^\infty$. Bounded incidence and (1) give bounded analytic maps into face $\ell^2$, with a convergent majorant power series on a fixed complex ball. Complexification here extends the real quadratic pairing bilinearly. The second estimate follows by the first at order three and the exact Hessian at zero. Thus the minimizer $a_*(y)$ in the slice is unique, analytic with all fixed derivatives uniformly bounded into $H$, and $E(y)=s(a_*(y))$. For the uniform analytic statement invert the free gradient equation in the $\|dv\|_2$ Hilbert space. Its derivative in $v$ at zero is identity. Subtract that linear term and apply contraction on a fixed small complex ball by (8), using the bounded lift $P y$.

## 6. Volume element in the slice

In the small chart, modulo a constant independent of all boundary and free logs, the interior Haar integral uses Lebesgue measure on $\mathcal V$ times $e^{J(a)}$, where
$$
 J(a)=\sum_{e\ {\rm free}}\log\frac{j(a_e)}{j(0)}
       +\log\det N(a),\qquad
 N(a)=\Delta^{-1/2}\delta_0 D(a)\Delta^{-1/2},
 \qquad \Delta=\delta_0 d .
 \tag{9}
$$
Here $j$ is the single-link exponential Haar density, and $D$ acts on interior gauge directions with zero boundary. To verify (9) use the map from the slice times the interior gauge group to the space of free links. In logs its derivative at the identity transformation consists of the inclusion of $\mathcal V$ and the columns of $D(a)$. The orthogonal complement of $\mathcal V$ has orthonormal columns $d\Delta^{-1/2}$. Projection of the gauge columns onto it gives (9) up to a constant determinant. Other group coordinates have the same formula relative to Haar by invariance. The map is injective by uniqueness, and its derivative is invertible by (5), so no count of copies occurs. The matrix $N(a)$ stays close to identity in operator norm for $\|a\|_4$ small.

The estimates needed for derivatives, for free bond arrays $u_i$, are
$$
 J(0)=J'(0)=0,\qquad
 |D^k J(a)[u_1,\ldots,u_k]|\le C_k
 \|u_1\|_2\|u_2\|_2\prod_{i=3}^k\|u_i\|_4,\quad k\ge2.
 \tag{10}
$$
They hold on a fixed small $\ell^4$ ball. For details, each row of $\Delta^{-1/2}$ has norm bounded independently of $R$, by the normalized Dirichlet sines and $R^{-4}\sum_{0<|k|\le CR}R^2/|k|^2\le C$. The factor $\Delta^{-1/2}\delta_0$ is a contraction. By (5) and the sitewise analytic formulas, a differentiated $N$ costs $C_k\prod_i\|u_i\|_4$ in operator norm by (1). Its Hilbert–Schmidt norm costs the same with any one input in $\ell^2$ by the row bound. With two specified inputs it costs $C_k\|u_1\|_2\|u_2\|_2\prod_{i>2}\|u_i\|_4$ in trace norm by summing the rank-bounded single-edge terms, since the two outer row or column factors have bounded norms. In the trace derivatives of the log determinant use two Hilbert–Schmidt bounds if the specified inputs fall on different factors and the trace norm if they fall on the same one. All inverses are bounded. The local density term is immediate. The first derivative vanishes by constant conjugation and simplicity. These estimates also apply to the analytic extensions on a smaller complex ball.

