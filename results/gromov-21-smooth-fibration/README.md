# 29. G21, smooth fibration

Source — [G21, smooth fibration](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=16)

## Target from the shortlist

**Hard.** Upgrade short lifts to full parametric continuation on the free locus at the conjectured dimension.

## Statement check

[Gromov, Conjecture 21, page 16](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=16)
asks for Serre lifting at q ≥ n(n+1)/2 + n + 1. The preceding theorem
uses a higher dimension. I found no matching public Lean proof by
the conjecture number or the free immersion lifting property.

Here we isolate the compact circle and Euclidean target. Use periodic
coordinates with period one, write a metric as its positive speed squared,
and test continuity in parameters jointly with each spatial derivative.
Two independent velocity and acceleration coordinates witness freeness
via a nonzero minor. We seek a continuous transport for arbitrary families
of initial free curves and destination metrics, stationary wherever the
two speeds agree. Pullback to parameter space times an interval gives
homotopy lifting. This leaves higher dimensions and curved targets open.

## Partial result

[circle](lean/fibration/proof.lean) proves the stated transport for arbitrary
topological parameter spaces. Normalize both arclength primitives to
increase by one per period. Compose the inverse old primitive with
the new one and multiply the original curve by the ratio of lengths.
The determinant witnessing freeness picks up two powers of the scale
and three powers of the change of parameter's derivative. The chain
rule cancels the second derivative term. Continuity of the inverse
follows by bracketing between fixed arguments. The derivative formula
then gives joint continuity to every order by induction.

## Extended Lifting Results (`extensions.lean`)

[Extensions](lean/fibration/extensions.lean) expand `circle` in four directions:

1. **Explicit Serre Homotopy Lifting (`serre_homotopy_lifting_circle`)**: Full
   parametric homotopy lifting on $A \times \mathbb{R}$ fixing $t = 0$ identically (and
   stationary wherever $v(a, t) = v(a, 0)$).
2. **Higher-Dimensional Factor-Wise Free Product Tori (`product_torus_transport`,
   `product_torus_homotopy_lifting`)**: Continuous transport and Serre homotopy lifting
   for arbitrary-dimensional product tori $T^n \to \mathbb{R}^{\sum q_k}$, preserving
   factor-wise **$2n$-jet linear independence** ($\partial_k F, \partial_k^2 F$ linearly
   independent across decoupled coordinate blocks; mixed partials $\partial_j \partial_k F$
   vanish on product maps) while staying inside Gromov's dimension count
   $q \ge n(n+1)/2 + n + 1$ (`torus_free_dim_bound`, `torus_free_dim_bound_three`).
3. **Curved Non-Flat Riemannian Targets (`curved_target_transport`,
   `curved_target_homotopy_lifting`)**: Exact isometric transport and Serre homotopy
   lifting into any $2\alpha$-homogeneous ($\alpha > -1$) curved Riemannian target
   $(\mathbb{R}^{q+1}, h)$ with strictly positive-definite `HomogCurvedMetric` smooth on
   $\mathbb{R}^{q+1} \setminus \{0\}$ (`pos_def`, `smooth_on`) and curves avoiding the
   origin (`CurvedCurve.nonzero`), via nonlinear homothety scaling
   $s(a) = (\operatorname{len} v_a / \operatorname{len} u_a)^{1/(\alpha+1)}$.
   Instantiated both on the non-flat angularly warped metric `angularWarpedMetric`
   (`homogCurvedMetric_angularWarped`, smooth on $\mathbb{R}^{q+1} \setminus \{0\}$) and
   on the **globally $C^\infty$** non-flat polynomial warped metric `polyWarpedMetric`
   ($\alpha = 1$, `contDiff_polyWarpedMetric`, `homogCurvedMetric_polyWarped`).
4. **Genuine Full Gromov-Free 2-Torus Lifting at $q = 6 = s_2 + 2 + 1$
   (`genuine_free_torus2_r6`, `genuine_free_torus2_r6_compact`)**: Continuous parametric
   lifting of arbitrary product metrics $u_1(a, x_1)^2\,dx_1^2 + u_2(a, x_2)^2\,dx_2^2$ on
   $T^2$ into $\mathbb{R}^6$ (Gromov Conjecture 21's exact critical dimension for $n = 2$),
   with **genuine full 5-vector Gromov freeness** everywhere — all five vectors
   $\partial_1 F, \partial_2 F, \partial_{11} F, \partial_{12} F, \partial_{22} F$
   (including the mixed second partial $\partial_{12} F$) are linearly independent at every
   point of $T^2$. Full general-metric (non-product) lifting and higher-dimensional
   genuine free lifting remain open.

All 13 audited theorems in [audit.lean](lean/fibration/audit.lean) depend only on
`[propext, Classical.choice, Quot.sound]`.
