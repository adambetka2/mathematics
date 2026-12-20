# Can another bounded local observable do better?

[Overview](../recovery.md) · [Entropy comparison](comparison.md) · [Wilson packets](packets.md)

This additional argument uses local coordinates adapted to the requested support. It is independent of the packet lower bound. We keep the periodic thermodynamic-limit convention of [Packets](packets.md).

## Claim for review

Let $F,G$ be gauge-invariant measurable functions of the internal links of two vertex cubes of side $m\ge2$ in lattice units, with corresponding lower corners at $\ell^\infty$ distance $r\ge1$. With $\epsilon_\beta=\beta^{-1/12}(\log\beta)^{1/3}$, for sufficiently large $\beta$,
$$
|\operatorname{Cov}(F,G)|\le C\|F\|_\infty\|G\|_\infty
\left[m^{7/3}\epsilon_\beta + (m/r)^8\right]. \tag{1}
$$
This is an absolute decorrelation bound with a coupling-dependent error floor. It gives no large-distance clustering theorem at fixed coupling. Its interest is uniformity over bounded tests, including functions changing with $\beta$.

In particular, at separations $r/m\to\infty$ there is no surviving covariance for uniformly bounded observables with $m=o(\beta^{1/28}(\log\beta)^{-1/7})$. By truncation and Cauchy–Schwarz the same holds for any such family whose **squares** are uniformly integrable. This last condition concerns the ordinary Wilson probability measure. Normalization in a reflected Hilbert norm alone gives no such control.

## 1. Adapt the tree to the observable

Normalize the suprema to one. We may suppose $m^{7/3}\epsilon_\beta\le1$ and $r\ge 100h$ with $h=32m$. Outside these restrictions enlarge the absolute constant. In the proof we first fix $\beta,m,r$ and take $n$ arbitrarily large.

Use large tiles as in [Comparison](comparison.md), with
$$
L=\left\lfloor L_0/h^{2/3}\right\rfloor,\qquad L_0=\beta^{1/6}(\log\beta)^{1/3}.
$$
The stated bound on $m$ implies $L\gg h$ uniformly for large $\beta$. Subdivide each tile into rectangular cells with axis lengths between $h$ and $2h$ vertices. Place an ordered tree in each cell, rooted at its lower corner. Connect the roots by an ordered tree on the coarse grid of cells, realizing each coarse edge by a straight segment. Each segment uses existing cell-tree edges and one new link between cells. Thus the union is a tree in each tile.

The ordered path to a cell root followed by the ordered path within a cell differs from the direct ordered path by at most $CLh$ adjacent swaps. Only the last four short segments need to be interleaved with the earlier ones. For a fundamental circuit use this comparison at both endpoints plus the $O(L)$ swaps for the direct ordered paths. Hence $M\le CLh$. All conditions for (10) of [Comparison](comparison.md) hold. In particular $M^2/\sqrt\beta\lesssim h^{2/3}\epsilon_\beta^2=o(1)$.

Use the space $\mathcal H_0$ of internal exact curls with all cut-face coordinates added as in that proof. Let $X$ consist of the linear curls $d_{\rm int} A$ augmented by independent standard normals on the cuts. Write $\gamma_0$ for the standard Gaussian on $\mathcal H_0$. We have
$$
H(\mathcal L(X)\mid\gamma_0)\le C V h^{2/3}\epsilon_\beta^2. \tag{2}
$$

The advantage of the adapted tree is exact reconstruction inside each cell. The restricted linear curl determines all the log coordinates there since the cell-tree edge values vanish. Exponentiating gives the actual internal links in that gauge. Thus even a discontinuous gauge-invariant test inside a cell is a bounded function of these **linear** coordinates, with no Taylor remainder in evaluating the test. The same formula defines the test on Gaussian input by exponentiation for every real argument.

## 2. Uniform conditioning of the local curl restriction

Select two such cells whose lower corners are separated by at least $50h$. Let $B$ restrict a global face array to their internal face coordinates, with codomain the direct sum of the two spaces of exact curls. On the full ambient space take orthogonal projection onto this codomain after restriction. Write $P$ and $P_0$ for the torus and enlarged tile projections. On the stated codomain,
$$
 c I\le BPB^*\le BP_0B^*\le I . \tag{3}
$$

To see the lower bound, take an exact curl $y$ on one cell, choose its minimal norm edge potential $a$, and note $\|a\|\le Ch\|y\|$. Here are details. Orthogonality to all gradients gives $d_0^*a=0$. The one-form Laplacian $d_0d_0^*+d_1^*d_1$ on a product of four paths acts diagonally by direction. In direction $i$ the diagonal term is the sum of the edge Laplacian in $i$ and the three vertex Laplacians in the transverse coordinates. The mixed differences cancel since they commute on the product. The edge Laplacian on a path of $s$ vertices has diagonal 2 and adjacent entries $-1$ on $s-1$ edges, with least eigenvalue $4\sin^2(\pi/(2s))$. Taking the quadratic form proves the norm bound.

Extend $a$ by reflection in each face of the rectangle, reversing link signs with the orientation. This is pullback along the coordinate folding map, so its curl is the reflected $y$ with the corresponding orientation. In a collar of width $2h$ this only multiplies both norms by a fixed constant. Multiply the extended edge field by a cutoff equal to one on the cell, zero before the end of the collar, changing by at most $C/h$ between incident edges. Subtracting a common cutoff value on each plaquette gives
$$
\|d(\chi a_{\rm ext})\|\le C(\|y\|+h^{-1}\|a\|)\le C'\|y\|.
$$
The two collars are disjoint. The sum of these extensions is a bounded right inverse to restriction on exact curls, with norm independent of cell size. Duality gives (3). All arguments work color by color.

## 3. Spread the entropy cost over translations

Index by $i$ the translations of the given pair of supports placing **both** cubes inside cells. There are at least $V/2$ such translations. Indeed for each cube and each axis at most a fraction $m/h$ of offsets straddle a cell boundary. The containing cells are then well separated. Write $B_i$ for their joint restriction and $\Sigma_i=B_iP_0B_i^*$. Put $U_i=\Sigma_i^{-1/2} B_i|_{\mathcal H_0}$. These maps have orthonormal rows. Each face coordinate occurs in at most $C h^4$ restrictions, counting multiplicity. Estimate (3) gives
$$
\sum_i U_i^*U_i\le C h^4 I.
$$

We use the Gaussian projection entropy inequality, a form of [entropy subadditivity](https://arxiv.org/abs/0710.0870). For coisometries $U_i$ with $\sum U_i^* U_i\le K I$, the sum of the relative entropies of the projected laws with respect to their standard Gaussians is at most $K$ times the original relative entropy. For completeness, evolve the density by the standard Ornstein–Uhlenbeck semigroup. This commutes with the projections. Differentiating a marginal density in its row space shows that the marginal relative score is the conditional expectation of the projected relative score. Jensen and the operator bound give the assertion for the relative Fisher informations. Integrate along the flow, using Gaussian integration by parts to differentiate entropy and convergence to the constant density. One can first clip the density above and below, normalize it, and smooth for positive time. Clipping converges in entropy for a finite entropy input, smoothing decreases entropy, and lower semicontinuity passes the marginal inequalities to the limit.

Applying this to (2) and undoing the whitening, the average marginal relative entropy is at most $C h^{4+2/3}\epsilon_\beta^2$. By Pinsker and Jensen the average total variation distance to the joint cell Gaussian with covariance $\Sigma_i$ is at most $C h^{7/3}\epsilon_\beta$.

## 4. Remove the artificial boundaries

Replace $\Sigma_i$ by $\Sigma'_i=B_iPB_i^*$. By (3), the Gaussian total variation error is bounded by $C\|\Sigma_i-\Sigma'_i\|_{\rm HS}$. This follows from the centered Gaussian relative entropy formula and the bound on $u-1-\log u$ by a constant times $(u-1)^2$ on the relevant compact spectral interval. The covariance difference is positive and has operator norm at most one. Its squared Hilbert–Schmidt norm is at most its trace. Since each coordinate occurs at most $Ch^4$ times and $\operatorname{tr}(P_0-P)\le CV/L$, the average squared error is at most $C h^4/L$. The average error is bounded by $C h^{7/3}\epsilon_\beta$. We can therefore choose a single translation for which the **joint** law differs from the corresponding torus Gaussian by at most this order, and the same is true of both marginals. The original expectations of the tests are invariant under this common translation.

## 5. Bound the Gaussian covariance

For fixed $m,r$ the torus projection entries converge to infinite-lattice entries uniformly over the finitely many local displacements. The latter obey $|P_{pq}|\le C(1+|p-q|)^{-4}$. Indeed the multiplier $q\wedge\iota_{\bar q}/|q|^2$ is smooth off zero, with derivatives of order $j$ bounded by $C_j|k|^{-j}$ near zero. A smooth dyadic partition and five integrations by parts in a largest displacement coordinate bound the piece at frequency $s$ by $Cs^4(1+s|p-q|)^{-5}$. Sum over dyadic $s\le1$ and include the smooth periodic remainder. The distant-cell cross covariance consequently has operator norm at most $Ch^4/r^4+o_n(1)$ by its Hilbert–Schmidt norm, which remains true after whitening each marginal by (3).

A centered test in either cell is orthogonal to the Gaussian linear functions. Indeed the reconstructed links transform by simultaneous conjugation under a common color rotation and the test is invariant. The only invariant color vector in the adjoint representation is zero. Diagonalize the whitened cross covariance by singular value decomposition. In the product Hermite basis the cross expectation pairs equal multi-indices, with factors the products of the associated singular values to the indicated powers. This follows by expanding the Gaussian exponential generating functions. All terms have degree at least two, so the covariance of the two bounded tests is at most the **square** of the largest singular value. This gives $C(h/r)^8+o_n(1)$.

Combine the three errors and take the thermodynamic subsequence. First use bounded continuous test functions. On a fixed finite window of compact link space, continuous tests approximate bounded measurable ones in ordinary $L^2$ with the same bound. Averaging the approximants over the local gauge group enforces invariance and preserves convergence. This proves (1).

## Why the estimate stops

The entropy per site is small, yet the entropy available to a growing set can add up. The factor $m^4$ in the projected estimate records this issue. The proof does not give a dimension-free bound on the maximal correlation of arbitrary $L^2$ tests. Nor can it exclude a signal from a family normalized by a vanishing reflected norm.
