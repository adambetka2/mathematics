# Maps with equal induced metrics

[Gromov, question 78](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=69) asks for approximation of continuous tuples by $C^r$ maps inducing equal metrics. For equality of pullback tensors the threshold is sharp. For positive definite pullbacks the argument gives a sufficient range. The results below hold both for compact-open approximation and for a prescribed positive continuous error on the whole manifold.

**Maps allowing a degenerate common tensor.** Fix $n,q\ge 1$, $k\ge 2$, and a positive integer $r$ or $r=\infty$. On every nonempty Hausdorff second-countable smooth boundaryless $n$-manifold the following approximation property holds exactly when $q\ge n$. Given continuous $f_1,\ldots,f_k$ into $\mathbb R^q$, a compact subset $K$ and $\varepsilon>0$, there exist global $C^r$ maps $g_a$ with identical Euclidean pullbacks everywhere and $\|g_a-f_a\|<\varepsilon$ on $K$. Here “on every” is inside the equivalence. The obstruction uses $\mathbb R^n$. See [the statement and source notes](docs/equal_pullbacks.md) and [the Lean proof](lean/Gromov/EqualMetrics/MapThreshold.lean).

**Immersions in the range $q\ge 2n$.** For the same manifolds and any positive finite number of maps, including one, $q\ge 2n$ suffices for global smooth immersions with the same positive definite pullback and the same approximation requirement. The proof uses the [immersion statement](docs/common_immersions.md) and its [Lean implementation](lean/Gromov/EqualMetrics/ImmersionRange.lean). This leaves $n<q<2n$ outside this sufficient range.

**Fine approximation.** Both conclusions above hold with $\|g_a(x)-f_a(x)\|_\infty<\varepsilon(x)$ at every $x\in M$ for any continuous $\varepsilon:M\to(0,\infty)$. This allows unbounded data and errors tending to zero at infinity. See [the precise statements](docs/fine_approximation.md) and [the Lean proof](lean/Gromov/EqualMetrics/FineThreshold.lean).

Write $s_n=n(n+1)/2$ and $T^n=\mathbb R^n/\mathbb Z^n$. A pair $(f_1,f_2)$ has equal metrics if and only if the map $(f_1,f_2)\colon M\to\mathbb R^{q,q}$ is isotropic for the split form $|y_1|^2-|y_2|^2$.

**Theorem 1 (above $s_n$).** Let $n\ge1$, $q>s_n$ and $m\ge1$. For continuous $f_1,\dots,f_m\colon\mathbb R^n\to\mathbb R^q$, a compact $K\subset\mathbb R^n$ and $\varepsilon>0$, there are smooth immersions $g_1,\dots,g_m\colon\mathbb R^n\to\mathbb R^q$ that all induce the same metric on $\mathbb R^n$ and satisfy $|g_a-f_a|<\varepsilon$ on $K$. If the $f_a$ are $\mathbb Z^n$-periodic, the $g_a$ can be chosen $\mathbb Z^n$-periodic and $\varepsilon$-close everywhere, which gives the statement on $T^n$.

**Theorem 2 ($q=n$).** Let $M$ be a connected Hausdorff smooth $n$-manifold with more than one point. If $f_1,f_2\colon M\to\mathbb R^n$ are smooth, induce equal metrics, and $(f_1,f_2)$ is an immersion, then $f_2=Of_1+c$ with $O$ orthogonal. Hence there are continuous $f_1,f_2$, a compact $K$ and $\varepsilon>0$ admitting no such approximation.

**Theorem 3 (dimension one without immersion).** For $n=q=1$, smooth $m$-tuples with $|f_1'|=\dots=|f_m'|$ are $C^0$-dense on compact subsets of $\mathbb R$ and among $1$-periodic functions.

**Theorem 4 (rigidity below $s_n$).** Let $q<s_n$ and $M$ connected. For a generic smooth $f_1\colon M\to\mathbb R^q$, every smooth $f_2$ with the same induced metric is $Of_1+c$ with $O$ orthogonal.

**Theorem 5 (isotropic maps).** If $q_++q_-\le s_n+n$, no isotropic immersion of an open set of $\mathbb R^n$ into $\mathbb R^{q_+,q_-}$ admits a prolonged differential right inverse of the linearized metric operator. In particular equal-metric pairs are never infinitesimally invertible when $s_n<2q\le s_n+n$. At $(n,q_+,q_-)=(2,3,3)$, just above the band, there is an isotropic immersion with an explicit first-order smooth right inverse.

**Theorem 6 (regular locus and open manifolds).** Let $q_++q_->s_n$. There is an open jet relation $\Omega$, invariant under diffeomorphisms of the source, whose holonomic sections into $\mathbb R^{q_+,q_-}$ form an open dense set of immersions of every manifold $M^n$, with short parametric homotopy lifting for the metric equation. Given a smooth family of local $\Omega$-regular solutions around the cube $`[0,1]^{n-1}\times\{0\}`$, there is a global $\Omega$-regular solution on $\mathbb R^n$ for the zero metric, and on the open slab $(0,1)^{n-1}\times\mathbb R$ for metrics pulled back from $\mathbb R^{n-1}$; this is the open-manifold argument of [Gromov, pp. 52–53](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=52).

Theorem 4 alone does not exclude approximation in the immersion question.

## Proof

### Maps allowing a degenerate common tensor

*Grid.* Scale the tuple into $\mathbb R^{kq}$. Multiply by a cutoff equal to one on $K$ and smooth with compact support. For each choice of $n+1$ coordinates the corresponding smooth image has Hausdorff dimension at most $n$. After a small translation it misses all points with these coordinates half-integral. Compactness gives a width for continuous rounding to integers with transitions confined to those half-integer strips. This sends the whole manifold into a finite union of unit grid faces of dimension at most $n$. (`thin_image`, `shift_exists`, `skeleton`)

*Folds.* For each coordinate take its distance to the nearest integer. Sort those distances and keep the largest $q$. On a face of dimension at most $q$ every ignored coordinate is zero. On each of finitely many compact pieces the resulting map preserves every distance. The initial map sends all vertices to zero. A map with this piecewise property is short on every convex face, by subdivision along a segment. (`seed_tiled`, `Tiled.short`)

Move a vertex $a$ to $b$ by keeping the old map $f$ where $|b-f(x)|\le |a-x|$. Elsewhere in its star, follow the ray from $a$ through $x$ to an equality point $y$ and map the segment linearly to $[b,f(y)]$. Two choices of $y$ give the same answer by equality in the triangle inequality. Cones over the old equality pieces preserve distances by polarization. This adapts the extension construction discussed by [Petrunin and Yashinski](https://anton-petrunin.github.io/papers/pdp-maps/pdp-minimum.pdf). On a boundary face opposite $a$, a neighboring vertex $c$ satisfies $|x-a|^2-|x-c|^2=1$. Thus if all adjacent vertex images lie within $1/(2D)$ of $b$, where $D$ bounds the diameter, the boundary stays fixed. Make small moves in sequence towards the same small multiple of each required coordinate projection. The resulting errors on unit cubes are uniformly bounded. (`Ray.unique`, `Tiled.move`, `Cube.guard`, `realize`, `grid_fold`)

*Smoothing.* Choose neighborhoods of centers $z_i$ in the grid so that any piece meeting a neighborhood contains its center. Use one smooth partition of unity subordinate to their preimages. For each folded map $F$, average the images $F(z_i)$ with these weights. At each point all active centers lie together in a distance-preserving piece for each map. For two vectors $c,d$ of directional derivatives of the partition, the sums of both vectors vanish. Thus
$$
-2\left\langle \sum_i c_i F(z_i),\sum_j d_j F(z_j)\right\rangle
=\sum_{i,j}c_i d_j\,|F(z_i)-F(z_j)|^2
$$
is independent of the chosen map. The final common rescaling makes all three errors smaller in total than $\varepsilon$. (`zero_moment`, `blend_metric`, `smooth_tiles`, `sufficient`)

*Necessity.* For $q<n$, two maps can give the $q+1$ coordinate functions of an identity map on a unit ball in $\mathbb R^{q+1}$. Equal pullbacks force equal differential kernels, so the combined approximation $H$ has deficient rank everywhere. Its image has measure zero. But a $1/4$ approximation covers the open ball of radius $1/4$. For each $y$ therein apply Borsuk–Ulam on the max-norm sphere to $(x,t)\mapsto(1+t)(H(x)-y)$. Antipodal equality forces $\|x\|<1$, hence $|t|=1$ and one of the two images is $y$. (`ball_image`, `derivative_detects`, `common_kernel`, `obstruction`, `map_threshold`, `pair_threshold`)

### Immersions in the range $q\ge 2n$

**Projection.** Use the grid in the product of the target spaces with one extra real coordinate. Write $h$ for the smooth scaled data, $b$ for a shift and $w=h(x)+b$. The shift can vary in an open set while all values of $w$ lie in a compact set avoiding simultaneous half-integers in $q+1$ coordinates. Let $\delta$ be the $(q+1)$-st smallest distance of a coordinate of $w$ to a half-integer. Round continuously, interpolating linearly across strips of half-width $\delta$. This gives a point $y=Z(w)$ of the $q$-skeleton. For some $q+1$ coordinates $i$ and integers $m_i$,
$$
w_i = m_i + \tfrac12 + 2\delta\,(y_i-m_i-\tfrac12).
$$
All $q+1$ equations hold even for ties. Outside the compact window one can bound the width from below to get a globally continuous $Z$. (`snap_affine`, `radial_incidence`, `radial_window`)

**Common centers.** Use the grid folds for the $k$ outputs. Call a center compatible at $y$ when it belongs to every compact piece containing $y$, for all the folds. Compatibility with a fixed center is open in $y$. For each of the finitely many possible intersections of pieces, select pairs of points $(u_i,v_i)$ in that intersection whose differences span its direction space. Add pairs with $u_i=v_i$ for a finite cover by small neighborhoods. Choose weights $r_i$ making a smooth partition over the window with active $u_i$ compatible and within unit distance of $y$. Choose smooth nonnegative $\beta_i$ positive precisely when both endpoints are compatible. (`finite_chords`, `rich_sample`, `scheme_exists`)

**Variations.** Take any auxiliary smooth immersion $\tau$ into a finite-dimensional Euclidean space, supplied by the existing open dense regular locus. For linear functionals $A_i$, use the source combination
$$
Q(x)=\sum_i r_i(w)u_i+\sum_i \beta_i(w) A_i(1,\tau(x))(v_i-u_i).
$$
For each output replace the centers by their folded images, then rescale. The coefficient sum before scaling is one. Nonnegative smooth functions have derivative zero at their zeros. Thus the active derivative terms use compatible endpoints, and the distance identity for maps applies to the signed weights. This gives the same metric as the scaled $Q$. For zero perturbation the approximation is strict. It persists on an open set of joint parameters $(b,A)$ by compactness. (`Scheme.slope_live`, `Scheme.weight_profile`, `Scheme.output_metric`, `Scheme.open_error`)

**Rank.** Work in a countable covering by charts. For a rank defect pick $\ell$ with $D_\ell Q=0$ and some component $\ell_a=1$. At this point $y=u_j+z$ for a selected center and $z$ in a space $L$ of dimension $d$ spanned by active chords. Use the auxiliary variables $x,\ell,z,\delta$ of total dimension $2n+d+1$. Impose the $q+1$ grid equations, the normalization of $\ell$ and the vanishing of the orthogonal projection of $D_\ell Q$ to $L$. These $q+d+2$ scalar equations have surjective joint differential. The shift and $\ell_a$ supply the first $q+2$. For the remaining $d$ vary the functionals on the active chords. Each $D_\ell[\beta_i(1,\tau)]$ is nonzero, since vanishing of its first coordinate would force $D_\ell\beta_i=0$ and then its other coordinates give $\beta_iD_\ell\tau\ne0$. (`Scheme.column_live`, `Scheme.tests_onto`)

For $q\ge 2n$ the regular zero sets project to sets of Hausdorff dimension at most the parameter dimension minus one. The choices of chart, coordinates, integer parts, normalizing index, base point among the sampled centers and active subset are countable. The joint bad parameters have dense complement. Choose parameters in the open set giving approximation. This makes all outputs immersions everywhere. (`Scheme.fault_dim`, `Scheme.avoid`, `Scheme.immersive`, `immersion_range`, `pair_immersion_range`)

### Fine approximation on noncompact manifolds

**Grid and target.** Use one coordinate $o$ and one coordinate $(a,i)$ for every output component. Set $d_o=0$, $d_{a,i}=f_a^i/c$ with a fixed small $c>0$. Choose a common height $H=10+4\|d\|_\infty+R/\varepsilon$ for a constant $R$ depending only on the grid dimensions. Smooth each $(H+d_j)^2$ to within one. A shift of norm less than one leaves an error at most two. Apply radial rounding to the unit grid and change the spacing by linearly interpolating the map $m\mapsto\sqrt m$ on positive integers. Each visited box has all edge lengths between $1/(10H)$ and $1/H$. At a vertex $v$ in physical coordinates the prescribed output is $c(v_{a,i}-v_o)$. Subtracting the common coordinate cancels the height. The bound for any convex average from a common piece is $R/H<\varepsilon$. (`data_exists`, `Offset.cell`, `Weights.estimate`)

**Compatibility on the infinite grid.** Each vertex moves toward its target at a finite list of times, with the time step chosen using its finitely many incident boxes. Each box therefore requires a finite list. On a shared face, the adjustment depends only on the previous map restricted to that face and on the move at a vertex of the face. Moves at all other vertices leave it fixed. Sorting the union of two lists proves agreement on intersections and gives a single map for every member of the tuple. (`Run.localize`, `scheduled_global`)

**Locally finite smooth averages.** In unscaled coordinates intersect the closed pieces of all folds. In each cube and a finite cover by small balls, sample finitely many chords spanning each possible intersection affinely. There are countably many chords in total. Assign a smooth nonnegative weight to each chord, positive exactly where the rounding depth is positive, the first endpoint is nearby, and both endpoints belong to every piece containing the rounded point. Only finitely many terms occur near each positive-depth point. Normalizing the sum gives smooth local formulas. The two endpoints share their weight using a linear functional evaluated at $(1,\tau(x))$ for a bounded auxiliary immersion $\tau$. An open ball of choices around half the first coordinate keeps the averages convex. (`samples_exist`, `smooth_samples`, `Weights.result_local`, `bounded_background`)

**Simultaneous rank.** For each finite index set and positive integer denominator bound there is a globally smooth finite formula agreeing with the normalized weights on that window. The projected regular zero sets in the finite rank test are contained in countable unions of compact sets of empty interior. Indeed, the implicit function theorem supplies local Lipschitz parameterizations on closed balls of dimension below the parameter dimension. Restriction from the countable product of open balls to each finite set of coordinates is open and continuous. Baire's theorem allows one shift and one choice of parameters on all windows and charts. The grid spacing change is affine on each visited face with positive diagonal entries, so vanishing of a zero-sum weighted derivative after the change implies vanishing before it. The distance identity transfers the rank to every map when $q\ge 2n$, and transfers the metric for all $q\ge n$. (`regular_neighborhood`, `Weights.regular_generic`, `warp_vanish`, `simultaneous`)

### Theorem 1

**Step 1. Linear form of the equation.** Put $u=(f_1+f_2)/2$ and $v=(f_1-f_2)/2$. Then $f_1^*e-f_2^*e=2L_u(v)$ with
```math
L_u(v)_{ij}=\partial_iu\cdot\partial_jv+\partial_ju\cdot\partial_iv ,
```
so equal metrics means $L_u(v)=0$, a linear equation in $v$. (`phi_add_eq_phi_sub_of_variation_eq_zero`)

**Step 2. A periodic fitting map.** For $q>s_n$ there is an algebraic right inverse of $L_u$, polynomial in a finite jet of $u$ divided by a power of a polynomial $b$. There is a smooth $\mathbb Z^n$-periodic map $\psi$ with $|b(j^k\psi)|\ge c_0>0$ everywhere, taken from the dense set of regular maps $T^n\to\mathbb R^q$. (`Plan.uniform`, `exists_periodic_fitting_map`)

**Step 3. High frequency.** Smooth $u$ and $v$ periodically. (`periodic_mollify`) Put $u_N(x)=u(x)+N^{-1}\psi(N^px)$. In the variable $y=N^px$ the jet of $u_N$ is dominated by that of $\psi$, so $|b|\ge c_0/2$ and the right inverse is defined with polynomial bounds. (`recipe_poly_bound`) Solve $L_{u_N}(w_N)=L_{u_N}(v)$ with the right inverse; $w_N$ is small for large $N$. Then $v_N=v-w_N$ satisfies $L_{u_N}(v_N)=0$, and $g_1=u_N+v_N$, $g_2=u_N-v_N$ have equal metrics, form a joint immersion and are $\varepsilon$-close. (`gromov78_torus`)

**Step 4. Compact sets and tuples.** On a compact $K$, make the data periodic on a large cube with a bump function and apply Step 3. (`gromov78_above_sn`) For tuples, each map is $\psi$ plus rescaled data, and a periodic nonlinear solver, applied cell by cell with a smooth partition into cells, corrects each map to induce the metric of the first. $\qquad\blacksquare$ (`gromov78_tuples_torus`, `gromov78_tuples_above_sn`)

Theorem 1 also gives approximation on $[0,1]^n$ under the stronger assumption $q>s_{n+1}$, which is proved separately by extension to one more dimension. (`gromov78_via_microextension`)

### Theorems 2 to 4

**Step 5. $q=n$.** If $(f_1,f_2)$ is an immersion and $f_1^*e=f_2^*e$, then $f_1^*e$ is positive definite, so $f_1$ and $f_2$ are local diffeomorphisms and $f_2\circ f_1^{-1}$ is locally a Euclidean isometry, hence affine. Connectedness makes the affine map global. Pairs far from congruent cannot be approximated. $\qquad\blacksquare$ (`local_euclid_isometry_affine`, `equal_metric_immersion_obstruction_at_n`)

**Step 6. Dimension one.** Take smooth steps $B_\sigma$ from $0$ to $1$, one for each sign pattern $`\sigma\in\{\pm1\}^m`$, whose derivatives have disjoint supports. On each short interval the $a$-th function moves by $\sigma_a$ times a common amount through the step $B_\sigma$, with the patterns chosen to follow the targets. At each point at most one step moves, so all derivatives have the same absolute value. $\qquad\blacksquare$ (`exists_disjoint_step_pair`, `gromov78_dim1_non_immersion`, `exists_disjoint_steps`, `gromov78_dim1_tuples_circle`, `gromov78_dim1_tuples_non_immersion`)

**Step 7. Below $s_n$.** This is the generic pseudo-Euclidean Cartan rigidity of the [Lorentzian lifting result](../gromov-lorentzian-lifting/), in the Euclidean signature. $\qquad\blacksquare$ (`cartan76_pseudo_euclidean`, `compact_rigidity_test_below_sn`)

### Theorem 5

**Step 8. The band.** For an isotropic immersion $F$, a tangential variation $dF(\xi)$ changes the zero metric by a Lie derivative, which is zero. So the linearized operator factors through the $q_++q_--n$ coordinates complementary to an invertible $n\times n$ block of $dF$. A prolonged right inverse for an operator with $q'$ unknown functions and $s_n$ equations requires $q'>s_n$. Hence $q_++q_->s_n+n$. (`exists_invertible_row_block`, `strict_threshold`, `isotropic_infinitesimal_obstruction`)

**Step 9. The witness.** An explicit isotropic immersion of an open set of $\mathbb R^2$ into $\mathbb R^{3,3}$, with an explicit right inverse of order one, is checked by direct differentiation. $\qquad\blacksquare$ (`isotropic_invertible_witness_23`)

### Theorem 6

**Step 10. Invariant locus.** Replace the chart-dependent regular locus of the uniform local inverse by the set of jets that become regular after some local diffeomorphism. It is open, contains the original domain and is invariant, and the lifting property carries over. (`OmegaInvLoc`, `diff_invariant_regular_locus`)

**Step 11. Open manifolds.** Glue the local solutions fiber by fiber over the cube, using parametric lifting and vertical shear diffeomorphisms, to get a regular solution near a slightly sheared cube. (`holonomic_r_approximation`) Squashing $\mathbb R^n$ or the slab into a neighborhood of the cube and back gives the global solution. $\qquad\blacksquare$ (`open_manifold_submersion_h_principle`)

## Lean

| File | Content |
|---|---|
| [EqualMetrics.lean](lean/Gromov/EqualMetrics.lean) | Library root |
| [Statement.lean](lean/Gromov/EqualMetrics/Statement.lean) | All statements |
| [CommonMaps.lean](lean/Gromov/EqualMetrics/CommonMaps.lean) | Universal map and pair statements |
| [MapThreshold.lean](lean/Gromov/EqualMetrics/MapThreshold.lean) | Both equivalences |
| [MapAudit.lean](lean/Gromov/EqualMetrics/MapAudit.lean) | Expanded statements and axiom checks |
| [CommonImmersions.lean](lean/Gromov/EqualMetrics/CommonImmersions.lean) | Smooth immersion targets |
| [ImmersionRange.lean](lean/Gromov/EqualMetrics/ImmersionRange.lean) | Sufficient range for tuples and pairs |
| [ImmersionAudit.lean](lean/Gromov/EqualMetrics/ImmersionAudit.lean) | Expanded immersion statements and axiom checks |
| [FineMaps.lean](lean/Gromov/EqualMetrics/FineMaps.lean) | Pointwise approximation targets |
| [FineThreshold.lean](lean/Gromov/EqualMetrics/FineThreshold.lean) | Fine approximation for tuples of maps and immersions |
| [FineAudit.lean](lean/Gromov/EqualMetrics/FineAudit.lean) | Expanded fine statements and axiom checks |
| [DiffInvariant.lean](lean/Gromov/EqualMetrics/DiffInvariant.lean) | Invariant regular locus |
| [Hprinciple.lean](lean/Gromov/EqualMetrics/Hprinciple.lean) | Approximation near cubes and open manifolds |
| [Obstruction.lean](lean/Gromov/EqualMetrics/Obstruction.lean) | Isotropic band, the $(2,3,3)$ witness, $q=n$ and rigidity below $s_n$ |
| [Gromov78.lean](lean/Gromov/EqualMetrics/Gromov78.lean) | Pairs above $s_n$, on the torus and in dimension one |
| [Gromov78Tuples.lean](lean/Gromov/EqualMetrics/Gromov78Tuples.lean) | Tuples above $s_n$ and in dimension one |
| [StatementAudit.lean](lean/StatementAudit.lean) | Checks of the statements |
