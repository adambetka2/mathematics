# Maps with equal induced metrics

[Gromov, question 78](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=69) asks whether pairs, or tuples, of continuous maps $M^n\to\mathbb R^q$ can be approximated in $C^0$ by immersions that all induce the same metric.

Write $s_n=n(n+1)/2$ and $T^n=\mathbb R^n/\mathbb Z^n$. A pair $(f_1,f_2)$ has equal metrics if and only if the map $(f_1,f_2)\colon M\to\mathbb R^{q,q}$ is isotropic for the split form $|y_1|^2-|y_2|^2$.

**Theorem 1 (above $s_n$).** Let $n\ge1$, $q>s_n$ and $m\ge1$. For continuous $f_1,\dots,f_m\colon\mathbb R^n\to\mathbb R^q$, a compact $K\subset\mathbb R^n$ and $\varepsilon>0$, there are smooth immersions $g_1,\dots,g_m\colon\mathbb R^n\to\mathbb R^q$ that all induce the same metric on $\mathbb R^n$ and satisfy $|g_a-f_a|<\varepsilon$ on $K$. If the $f_a$ are $\mathbb Z^n$-periodic, the $g_a$ can be chosen $\mathbb Z^n$-periodic and $\varepsilon$-close everywhere, which gives the statement on $T^n$.

**Theorem 2 ($q=n$).** Let $M$ be a connected Hausdorff smooth $n$-manifold with more than one point. If $f_1,f_2\colon M\to\mathbb R^n$ are smooth, induce equal metrics, and $(f_1,f_2)$ is an immersion, then $f_2=Of_1+c$ with $O$ orthogonal. Hence there are continuous $f_1,f_2$, a compact $K$ and $\varepsilon>0$ admitting no such approximation.

**Theorem 3 (dimension one without immersion).** For $n=q=1$, smooth $m$-tuples with $|f_1'|=\dots=|f_m'|$ are $C^0$-dense on compact subsets of $\mathbb R$ and among $1$-periodic functions.

**Theorem 4 (rigidity below $s_n$).** Let $q<s_n$ and $M$ connected. For a generic smooth $f_1\colon M\to\mathbb R^q$, every smooth $f_2$ with the same induced metric is $Of_1+c$ with $O$ orthogonal.

**Theorem 5 (isotropic maps).** If $q_++q_-\le s_n+n$, no isotropic immersion of an open set of $\mathbb R^n$ into $\mathbb R^{q_+,q_-}$ admits a prolonged differential right inverse of the linearized metric operator. In particular equal-metric pairs are never infinitesimally invertible when $s_n<2q\le s_n+n$. At $(n,q_+,q_-)=(2,3,3)$, just above the band, there is an isotropic immersion with an explicit first-order smooth right inverse.

**Theorem 6 (regular locus and open manifolds).** Let $q_++q_->s_n$. There is an open jet relation $\Omega$, invariant under diffeomorphisms of the source, whose holonomic sections into $\mathbb R^{q_+,q_-}$ form an open dense set of immersions of every manifold $M^n$, with short parametric homotopy lifting for the metric equation. Given a smooth family of local $\Omega$-regular solutions around the cube $[0,1]^{n-1}\times\{0\}$, there is a global $\Omega$-regular solution on $\mathbb R^n$ for the zero metric, and on the open slab $(0,1)^{n-1}\times\mathbb R$ for metrics pulled back from $\mathbb R^{n-1}$; this is the open-manifold argument of [Gromov, pp. 52–53](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=52).

The range $n<q\le s_n$ remains open for the approximation question; Theorem 4 covers generic first maps below $s_n$ but does not exclude approximation.

## Proof

### Theorem 1

**Step 1. Linear form of the equation.** Put $u=(f_1+f_2)/2$ and $v=(f_1-f_2)/2$. Then $f_1^*e-f_2^*e=2L_u(v)$ with
$$
L_u(v)_{ij}=\partial_iu\cdot\partial_jv+\partial_ju\cdot\partial_iv ,
$$
so equal metrics means $L_u(v)=0$, a linear equation in $v$. (`phi_add_eq_phi_sub_of_variation_eq_zero`)

**Step 2. A periodic fitting map.** For $q>s_n$ there is an algebraic right inverse of $L_u$, polynomial in a finite jet of $u$ divided by a power of a polynomial $b$. There is a smooth $\mathbb Z^n$-periodic map $\psi$ with $|b(j^k\psi)|\ge c_0>0$ everywhere, taken from the dense set of regular maps $T^n\to\mathbb R^q$. (`Plan.uniform`, `exists_periodic_fitting_map`)

**Step 3. High frequency.** Smooth $u$ and $v$ periodically. (`periodic_mollify`) Put $u_N(x)=u(x)+N^{-1}\psi(N^px)$. In the variable $y=N^px$ the jet of $u_N$ is dominated by that of $\psi$, so $|b|\ge c_0/2$ and the right inverse is defined with polynomial bounds. (`recipe_poly_bound`) Solve $L_{u_N}(w_N)=L_{u_N}(v)$ with the right inverse; $w_N$ is small for large $N$. Then $v_N=v-w_N$ satisfies $L_{u_N}(v_N)=0$, and $g_1=u_N+v_N$, $g_2=u_N-v_N$ have equal metrics, form a joint immersion and are $\varepsilon$-close. (`gromov78_torus`)

**Step 4. Compact sets and tuples.** On a compact $K$, make the data periodic on a large cube with a bump function and apply Step 3. (`gromov78_above_sn`) For tuples, each map is $\psi$ plus rescaled data, and a periodic nonlinear solver, applied cell by cell with a smooth partition into cells, corrects each map to induce the metric of the first. $\qquad\blacksquare$ (`gromov78_tuples_torus`, `gromov78_tuples_above_sn`)

Theorem 1 also gives approximation on $[0,1]^n$ under the stronger assumption $q>s_{n+1}$, which is proved separately by extension to one more dimension. (`gromov78_via_microextension`)

### Theorems 2 to 4

**Step 5. $q=n$.** If $(f_1,f_2)$ is an immersion and $f_1^*e=f_2^*e$, then $f_1^*e$ is positive definite, so $f_1$ and $f_2$ are local diffeomorphisms and $f_2\circ f_1^{-1}$ is locally a Euclidean isometry, hence affine. Connectedness makes the affine map global. Pairs far from congruent cannot be approximated. $\qquad\blacksquare$ (`local_euclid_isometry_affine`, `equal_metric_immersion_obstruction_at_n`)

**Step 6. Dimension one.** Take smooth steps $B_\sigma$ from $0$ to $1$, one for each sign pattern $\sigma\in\{\pm1\}^m$, whose derivatives have disjoint supports. On each short interval the $a$-th function moves by $\sigma_a$ times a common amount through the step $B_\sigma$, with the patterns chosen to follow the targets. At each point at most one step moves, so all derivatives have the same absolute value. $\qquad\blacksquare$ (`exists_disjoint_step_pair`, `gromov78_dim1_non_immersion`, `exists_disjoint_steps`, `gromov78_dim1_tuples_circle`, `gromov78_dim1_tuples_non_immersion`)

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
| [DiffInvariant.lean](lean/Gromov/EqualMetrics/DiffInvariant.lean) | Invariant regular locus |
| [Hprinciple.lean](lean/Gromov/EqualMetrics/Hprinciple.lean) | Approximation near cubes and open manifolds |
| [Obstruction.lean](lean/Gromov/EqualMetrics/Obstruction.lean) | Isotropic band, the $(2,3,3)$ witness, $q=n$ and rigidity below $s_n$ |
| [Gromov78.lean](lean/Gromov/EqualMetrics/Gromov78.lean) | Pairs above $s_n$, on the torus and in dimension one |
| [Gromov78Tuples.lean](lean/Gromov/EqualMetrics/Gromov78Tuples.lean) | Tuples above $s_n$ and in dimension one |
| [Audit.lean](lean/Gromov/EqualMetrics/Audit.lean) | Axiom reports |
| [StatementAudit.lean](lean/StatementAudit.lean) | Checks of the statements |
