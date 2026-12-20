# Making a separating surface usable for two copies

[Probability estimate](shift-ancestry.md) · [Cylinder calculation](shift-cylinder.md)

Here $G$ is **simply connected**, in addition to the standing compactness and simple Lie algebra hypotheses. We will need to join two independent fields at a rough, possibly disconnected, union of three-dimensional faces. Just asking the links to match at a coordinate plane can be very unlikely. Moreover a jump between two fields of individually small curvature can create plaquettes of order one. This note gives a way to insert a common flat strip by modifying the two fields independently in a neighborhood of a surface.

## 1. Meshes and clean surfaces

Use the cells in [section 2 of the size estimate](shift-ancestry.md#2-a-coarse-partition-into-cells), with
$$
      t=b^{-1/2+1/100},\qquad \epsilon=b^{-1/2+1/200},
        \qquad H\asymp \epsilon^{-1/2}= b^{1/4-1/400}.
$$
Their sides are between $H$ and $2H$. Identify each site with its unit lattice coordinate, assigning a site on a cell boundary by the half-open convention when testing membership. For the geometric construction use the closed cells and their common faces as a cubical complex. All edges of the geometric cells consist of unit links. In particular $H\gg\mathcal L_b$ and $H^{-2}=o(t)$, uniformly for the indicated choices.

Let $S$ be a union of three-dimensional faces of these cells in a time interval, separating its two ends. We will take the interface between two cell colors, constant on the lower and upper ends with opposite values. We require for both copies that throughout every cell incident to $S$, and its neighbors up to a fixed number of further cell layers, the following hold:
* every chord is $\le\epsilon$,
* all faces are ordinary,
* there are no enclosing sets of selected covering labels or of selected ordinary small log terms.

It suffices to take e.g. five extra layers in maximum-norm cell adjacency. The middle condition follows from the first or the last on a configuration of positive weight. We call such an $S$ clean. No global condition on the field on either side is required.

## 2. A gauge on the complete three-skeleton near the surface

Consider first one copy and take all four-cells touching $S$, with their subfaces. In each of these four-cells, and in each lower-dimensional cell separately, a coordinate tree gauge puts the unit links within $C H\epsilon\le C'/H$ of identity. For a link, compare the coordinate path to its tail followed by the link with the coordinate path to its head. Commuting the last step through the later coordinate runs uses at most $8H$ square interchanges. Their costs add by unitarity.

We need a **consistent** gauge on the three-skeleton, and inside a thin collar of that skeleton in each four-cell. We give the extension details. On a $k$-cell, $k\le3$, suppose gauges have already been assigned on its boundary and all boundary links after this change have distance at most $C/H$ from identity. Compare the assigned gauge with the coordinate tree gauge of this cell by a left rotation at every boundary site. The values of this rotation differ by at most $C'/H$ on adjacent boundary sites by the two transformed-link bounds. It extends to the cell's lattice sites with the same bound up to a fixed factor. For $k=1$ connect the two endpoints by any minimizing path in a fixed bi-invariant metric. For $k=2,3$ use the following uniform extension argument.

Rescale the rectangular cell to the unit cube. Triangulate the boundary grid with bounded aspect ratio. On each simplex take affine interpolation of the vertex matrices followed by nearest group projection. This is well-defined for large $H$ in a uniform tubular neighborhood, agrees on shared subfaces, and has Lipschitz bound depending only on the preceding $C'$ and the group. The resulting boundary map has a continuous extension, by $\pi_1(G)=0$ for $k=2$ and $\pi_2(G)=0$ for $k=3$. For the latter one can use [Bott's theorem in Milnor, *Morse Theory*, Theorem 21.7](https://math.stanford.edu/~ralph/math215b/Milnor.pdf#page=61): the connected loop space has a CW model with no one-cells. For each boundary map take a Lipschitz extension by approximating a continuous fill uniformly by fine piecewise linear interpolation and projection, then joining the resulting close boundary values to the exact prescribed ones on an outer annulus. This joining uses short geodesics or projected segments. There is a uniform Lipschitz bound for the class of maps of the stated boundary Lipschitz constant. Indeed they have a finite net in uniform distance by compactness, with centers in the class. Fill the members of the net on the inner half cube. On the outer annulus interpolate radially between the prescribed boundary and the corresponding close net member using projected segments. The radial maps there have uniformly bounded Lipschitz constants. Restrict to the lattice. This proves the claimed extension.

Start with arbitrary gauge values on the vertices of the cell complex. Induction over its edges, faces and three-cells gives a common gauge; every transformed link on the three-skeleton is within $C/H$ of identity. The constants are independent of the number of cells because each stage uses only the preceding dimension. On each four-cell compare this new boundary gauge with its own coordinate tree gauge as above. Extend the relative rotation on the boundary just to the **outer collar** of that four-cell by radial projection from the center to the boundary, using the same projected boundary interpolation. The projection is uniformly Lipschitz in the outer half in rescaled coordinates. The gauges agree on common boundaries. This supplies a common gauge on a neighborhood of radius at least $H/10$ about $S$, with the link bound $C/H$ there. There is no extension across a whole four-cell and no assumption on $\pi_3(G)$. The proof uses the entire three-skeleton of the chosen cells, so self-contacts or extra components of the interface do not require a smoothness assumption on $S$.

## 3. Inserting a flat strip

In this gauge write the links in the collar as $\exp X_e$, $|X_e|\le C/H$. Multiply $X_e$ by a scalar cutoff of the distance of its midpoint to $S$, zero within $H/40$, one beyond $H/20$ and with Lipschitz constant $C/H$. On every affected plaquette the new chord is bounded by
$$
                              \epsilon+C/H^2<t/4                     \tag{1}
$$
for sufficiently large $b$. Indeed the oriented sum of the four logs differs from the original plaquette increment by $O(H^{-2})$ by matrix multiplication. The four cutoff values differ by at most $C/H$, so the new sum is a multiple between zero and one of the old one up to $O(H^{-2})$. The new product has the same quadratic error.

Return to the original frames away from $S$, but retain the new frames within $H/80$ of $S$. To do this extend the vertex gauge arbitrarily beyond the collar, use it for the first change of coordinates, and undo it on all vertices except those in the inner strip. This last abrupt choice is a gauge transformation and preserves all plaquette chords. The change to the original field is supported within $H/10$ of $S$. In the inner strip, allowing a one-link margin, **every link is identity in the actual frame**. Repeat independently on the second copy. A whole product of link balls about the new values of radius $c_G t$ on the modified neighborhood, with $c_G$ a small fixed number, keeps all affected chords below $t$ and puts all links within $H/100$ of $S$ at chord less than $t/10$ from identity. One can use the entire set of links of midpoint distance $\le H/9$ as the resampled set. Adjacent unchanged plaquettes in the larger collar were ordinary. The group balls have Haar mass at least $c'_G t^d$ each.

## 4. Local factors with no dependence across the interface

Retain the positive covering and the small log selections in [the size estimate](shift-ancestry.md#2-a-coarse-partition-into-cells). In the remaining last-scale density split each **ordinary** status factor as
$$
       g(f_p)=\prod_{e\in p} {\bf1}_{f(U_e)<t/10}
                 +\left(g(f_p)-\prod_{e\in p}{\bf1}_{f(U_e)<t/10}\right).    \tag{2}
$$
The second term is nonnegative since the first implies $f_p<t$ by the triangle inequality. Here $f(U_e)$ is a link chord at identity. Keep the flagged factors and discounts on their covering labels. Split each remaining short exponential per anchor, $a_x(U)>0$, into a positive constant lower bound and its nonnegative remainder. The $a_x$ include the two reference rows and the short action and its remainder, with the appropriate sign. Use all contributions at an anchor together. Their log costs on the compact group are bounded by a fixed power of $b$, uniformly in the finer history by the representation bounds. Their support radii are $O(\mathcal L_b)$. At fixed weak terminal index all constants above and below are thus uniform in the finer cutoff and period.

Call the second choices in (2) and in the short exponential splits active, retaining their full connected read sets, including the anchor and all vertices in the status test. For a short term use its whole support ball. In the first choice of (2) keep **single-link** factors. The statuses can be indexed at the base vertex of the corresponding face. The analogous support for a selected ordinary small log term or a covering label is the connected enclosing set used for dirty cells, including all its tests and anchor. A wall is open if none of these active or selected supports connects its two cell colors locally through the interface. In particular it suffices to have no such support meeting $S$ or the incident unit steps. For (2) at a face straddling a change of colors this requires the first choice on both copies. Membership in these tests can be defined solely from the supports, including the binary status choices, without inspecting the actual group values.

At a clean wall of section 1 the product balls of section 3 make the first choices possible throughout the required strip since $\mathcal L_b/H\to0$. One may for definiteness use a strip of width $H/300$ for the absence of all selected and active supports near $S$. If a support of a short exponential or of (2) could meet this strip, it lies within distance $H/100$ for large $b$. The conditional probability of choosing the constant term of each such exponential is bounded below by the ratio of its lower to upper bound. The first choice of (2) has probability one on its indicated product region. The labels of the covering and all selected small log terms are unchanged on each resampling, since their reads miss the full neighborhood. No new status is needed. This provides a strictly positive uniform cost for opening a **specified** clean wall on a cylinder of fixed finite cross section. The estimate for many walls under conditional integration is given in [the cylinder proof](shift-cylinder.md).

