# Four-dimensional SU(2) Wilson theory at β = 1.0235

The question is whether the four-dimensional Wilson lattice $SU(2)$ gauge theory has a spectral gap at couplings beyond strong coupling, uniformly in the volume. The polymer contraction and the bridge from a polymer representation to a transfer-matrix gap are set up in [SU(2) and U(1) separation](../ym-su2-u1-separation/). This folder moves the coupling to $\beta=2047/2000=1.0235$, proves Abelian controls at that coupling, and adds two independent ingredients: sheared brick tilings of $\mathbb Z^4$ and an abstract multiscale Poincaré inequality.

**Result.**

1. Conditional gap. Let $\beta=2047/2000$, $t=2\,400\,000$, credits $(c_4,c_3,c_2)=(1.1206,\ 1.0696,\ 0.3838)$ and $a=5\cdot10^{-5}$. Assume the Wilson partition functions on the boxes $(9t)^3\times3t$ and $(9t)^3\times6t$ have polymer representations whose weights satisfy the typed Kotecký–Preiss contraction with ratio $\rho_{\max}\le0.997$ (`Beta10235ExternalNumericalCert`, `Stride3PolymerRep`). Then the rectangle defect at scale $3t$ is at most $10^{-3}$, and for every spatial torus $n^3$ with $n\ge9t$ and every time step $a_t>0$ the transfer matrix has a spectral gap of at least
$$
\frac{\log(125/98)}{3t\,a_t},
$$
also in every nontrivial flux sector. The contraction survives a perturbation of the weights by a factor $1.003$. (`su2_10235_bridge`, `wilson_10235_transferGap_of_stride3_rep`, `perturbed_kp_stability_10235`)
2. Unconditional statements at β = 2047/2000. Enclosures of the character ratios; a bounded orbit of the bare $SU(2)$ recursion with exact $6j$ coefficients in the lowest channels; divergence of the corresponding $U(1)$ recursion; failure of the Abelianized $SU(2)$ recursion for every choice of credits.
3. Brick tilings. A sheared tiling of $\mathbb Z^4$ by bricks $Mn+[0,4]^4$ in which every lattice point lies in at most $5$ bricks, against $16$ for the cubic tiling.
4. Multiscale Poincaré inequality. An explicit gap bound for a finite chain of two-scale steps, and the fact that such chains with uniform constants cannot produce a gap decaying like $L^{-2}$.

**Open.** The polymer representation and its contraction in item 1 are not constructed in Lean; they are the input. Without them nothing is proved about the gap at $\beta=1.0235$. Nothing is proved for $\beta>1.0235$, and no renormalization chain of item 4 is constructed for Yang–Mills.

## Proof

**Step 1. Character ratios.** With $u_m(\beta)$ the normalized $SU(2)$ character coefficients and $I_1/I_0$ the $U(1)$ ratio, Lean encloses at $\beta=2047/2000$
$$
u_1\in(0.245390,\,0.245391),\quad u_2\in(0.040976,\,0.040977),\quad u_3\in(0.005175,\,0.005176),
$$
$$
u_4\in(0.000525,\,0.000526),\qquad I_1/I_0\in(0.454655,\,0.454656).
$$
(`su2_u1_bessel_enclosures_10235`, `u1_ratio_gt_4545_at_10235`)

**Step 2. The bare SU(2) recursion.** Iterating the bare three-component recursion from $0$ with the credits above keeps every iterate below $(0.017,\,0.006,\,0.007)$, and the three observables at that point are below $0.33$, $0.76$ and $0.83$. (`su2_exact_6j_bare_contraction_10235`)

**Step 3. Abelian controls.** The same recursion for $U(1)$ at this $\beta$ grows at least like $4\,(6/5)^k$ and is unbounded (`u1_l4_divergence_at_10235`). For the Abelianized $SU(2)$ recursion, after two steps some observable exceeds $1$ for every pair of positive credits (`abelianized_su2_global_failure_at_10235`). So the contraction in Step 2 uses the non-Abelian $6j$ structure.

**Step 4. From contraction to a gap.** The box size $t$ satisfies
$$
108\,t^4\,(c_4+8c_3+24c_2)\,e^{-at}\le10^{-3}
$$
(`explicit_box_threshold_10235`). Given the polymer representation with $\rho_{\max}\le0.997\le1$, the cluster expansion bounds the rectangle defect by this quantity, and a defect at most $10^{-3}$ gives the transfer-matrix gap and the flux-sector gaps. $\qquad\blacksquare$ (`wilson_rectDefect_of_stride3_rep`, `wilson_transferGap_of_defect`, `wilson_fluxSectorGap_of_defect`, `wilson_10235_transferGap_of_stride3_rep`)

## Numerical certificates

[certificate_10235_cpu.json](certificate_10235_cpu.json) and [certificate_10235_gpu.json](certificate_10235_gpu.json) record the contraction computation at $\beta=1.0235$ by the `ymcore` programs, with outward-rounded interval arithmetic on CPU and GPU: the largest core ratio is $0.99648$, the largest of $37$ audited channels $0.99438$, the tail ratio $0.94235$. [certificate_ir_100_gpu.json](certificate_ir_100_gpu.json) is the same computation at $\beta=1.00$. These files support the hypothesis of item 1 but are not checked by Lean, and they do not construct the polymer representation. The numbers stored in [Witness.lean](lean/Beta10235/Witness.lean) are checked only for the arithmetic relations between them (`cert_bounds_valid`).

[scripts/rg_handoff.py](scripts/rg_handoff.py) writes [rg_handoff_and_slack.json](rg_handoff_and_slack.json): the contraction slack $\rho_{\max}$ for $\beta\in[0.5,1.022]$ computed with `ymcore`, and a Monte Carlo blocking flow $16^4\to8^4\to4^4$ with two APE smearing steps at $\alpha=0.30$, for $SU(2)$ and $U(1)$ started at $\beta\in[1.5,4.0]$, with effective couplings read off from a plaquette calibration on $[0.1,4.0]$. In these runs the effective $SU(2)$ coupling decreases under blocking while the $U(1)$ coupling does not. This is numerical evidence only. The admissible slack pairs used in the text, such as $(1+0.003)\cdot0.997\le1$, are checked in Lean (`ir_basin_slack_certificates`, `ir_basin_slack_admissible_real`).

## Brick tilings of Z⁴

For a lower-triangular integer matrix with diagonal $s$, the closed bricks $Mn+[0,s]^4$, $n\in\mathbb Z^4$, cover $\mathbb Z^4$ and their half-open versions partition it (`lowerTri_exact_partition`). All incidence counts are translation invariant and reduce to the $s^4$ residues, where they are computed by kernel evaluation (`vertexMult_eq_residue`, `contactDim_lift_from_residues`).

For $s=4$ with off-diagonal entries $(1;\,1,2;\,1,2,3)$, every lattice point lies in at most $5$ bricks, every link in at most $4$, every plaquette in at most $3$, and every point is a corner of at most $2$ bricks. Two distinct bricks sharing a point meet in a $3$-dimensional face, and a point has at most $10$ touching pairs. For the cubic tiling with $s=4$ the counts at the origin are $16$, $8$, $4$, $16$ and $120$. (`simplicial4_vertex_mult_le_5`, `simplicial4_link_mult_le_4`, `simplicial4_plaq_mult_le_3`, `simplicial4_max_k4_corners_le_2`, `simplicial4_pure_3d_wall_nerve`, `cartesian4_origin_mult_eq_16`, `cartesian4_origin_touching_pairs_eq_120`)

For $s=3$ with off-diagonal entries $(1;\,1,2;\,1,1,2)$ the bounds are $6$ bricks per point, $5$ per link and $2$ corners, and every contact between bricks has dimension $2$ or $3$. (`staggered3_vertex_mult_le_6`, `staggered3_link_mult_le_5`, `staggered3_max_k4_corners_le_2`, `staggered3_no_1d_or_0d_contacts`)

## Multiscale Poincaré inequality

Let a chain of $K$ steps relate observable spaces with variances $\mathrm{Var}_j$ and Dirichlet forms $\mathcal E_j$. Assume each step splits $\mathrm{Var}_j(f)\le\mathrm{Var}_{j+1}(Pf)+V_j(f)$ with $V_j(f)\le\gamma_j^{-1}\mathcal E_j(f)$ and $\mathcal E_{j+1}(Pf)\le\theta_j\mathcal E_j(f)$, and that the last space has Poincaré constant $\gamma_K^{-1}$. Then
$$
\mathrm{Var}_0(f)\le\Big(\frac{\prod_j\theta_j}{\gamma_K}+\sum_j\frac{\prod_{i<j}\theta_i}{\gamma_j}\Big)\,\mathcal E_0(f),
$$
for any $\theta_j>0$ (`one_step_two_scale_poincare`, `finite_k_rg_inverse_gap_bound`). For a positive self-adjoint transfer matrix this is a spectral gap (`transfer_gap_of_finite_k_rg`). If the constants are bounded uniformly in the volume, the gap is bounded below uniformly, so a family of gaps at most $C/L^2$, as for free $U(1)$ Coulomb modes, cannot arise from such chains. (`finite_k_rg_volume_uniform_gap`, `u1_coulomb_non_entry`, `no_coulomb_decay_of_uniform_finite_k_rg`)

## Lean

| File | Content |
|---|---|
| [Certificate.lean](lean/Beta10235/Certificate.lean) | Character enclosures, bare recursion, Abelian controls and the conditional gap |
| [Witness.lean](lean/Beta10235/Witness.lean) | The certificate parameters and their arithmetic relations |
| [SimplicialBrickwork.lean](lean/Beta10235/SimplicialBrickwork.lean) | Sheared brick tilings of $\mathbb Z^4$ and their incidence counts |
| [FiniteRGBasin.lean](lean/Beta10235/FiniteRGBasin.lean) | The multiscale Poincaré inequality and the Coulomb control |
| [Beta10235.lean](lean/Beta10235.lean) | Library root |
