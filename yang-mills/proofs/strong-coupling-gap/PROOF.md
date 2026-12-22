# Strong-coupling mass gap for four-dimensional SU(2) lattice gauge theory

The [core library](../../lean/MassGap/Lattice/Wilson4D.lean) proves a spectral gap for the transfer matrix of the four-dimensional SU(2) Wilson action when $\beta<1/72$; here the range is extended to $\beta\le31/100$ by Dobrushin uniqueness arguments that use a sharp transport bound for SU(2).

Setting. The Wilson action on a periodic lattice is $\beta\sum_p\tfrac12\mathop{\mathrm{tr}}U_p$ with product Haar measure on SU(2). For a spatial torus $(\mathbb Z/n)^3$ let $T_n(\beta)$ be the Wilson transfer matrix on the gauge-invariant Hilbert space, $\Omega_n$ its normalized ground state and $\lambda_n$ its top eigenvalue. For $a>0$ and $m>0$, a transfer gap means that $T_n$ is self-adjoint and nonnegative, $T_n\Omega_n=\lambda_n\Omega_n$, and on the orthogonal complement of $\Omega_n$ the normalized operator $T_n/\lambda_n$ has norm at most $e^{-am}$. A sector gap on a $T_n$-invariant subspace $W$ means $`\langle\psi,T_n\psi\rangle\le\lambda_ne^{-am}\|\psi\|^2`$ for $\psi\in W$. The center flux sectors are the eigenspaces of the three center symmetries labelled by $`e\in\{0,1\}^3`$.

**Theorem.** Let $0\le\beta\le31/100$ and $a>0$. There are $n_0\ge3$ and $m>0$ such that for every $n\ge n_0$ the transfer matrix $T_n(\beta)$ has a transfer gap with constants $a,m$, and has a sector gap with the same constants on every flux sector $e\ne0$. The proof gives $m=\log(125/98)/(t_0a)$ for an integer $t_0\ge3$ depending on $\beta$, with $n_0=3t_0$.

**Theorem (smaller $\beta$).**

1. For $0<\beta<2/9$ and local observables $F,G$ on a periodic lattice of size $L^3\times T$ with $L,T\ge2$, depending on link sets $A,B$,

   $`\displaystyle |\mathop{\mathrm{Cov}}(F,G)|\le 2\Big(\sum_{e\in A}v_e\Big)\mathop{\mathrm{osc}}(G)\,\Big(\frac{9\beta}{2}\Big)^{d(A,B)}`$

   when $F$ has chordal Lipschitz constants $v_e$, and the same with $`4\max|F|\,|A|`$ for bounded measurable $F$. Expectations of local observables in periodic and in open boxes converge to the same infinite-volume limit. This limit, with time reflection, is an Osterwalder–Schrader system whose transfer matrix has gap $-\log(9\beta/2)$.
2. For $0\le\beta<2/7$ the pressure satisfies $P_L(\beta)\le3/2000$ for all large $L$.

The range $\beta\le0.31$ is strong coupling, far from the crossover near $\beta\approx2.25$ and from the continuum limit. The gap is measured in lattice units and says nothing about the continuum.

## Proof

**Step 1. Transport on SU(2).** For $V\in\mathbb R^4$ let $\mu_V$ be the probability on SU(2) with density proportional to $e^{\langle u,V\rangle}$. If $f$ is $L$-Lipschitz for the chordal distance, then
```math
|\mathbb E_{\mu_{V'}}f-\mathbb E_{\mu_V}f|\le\frac L4\,|V'-V| .
```
It is first proved for $C^1$ functions by the Weyl integration formula and a canonical comparison, then for all Lipschitz $f$ by uniform approximation. A total variation bound covers bounded measurable $f$. (`su2Haar_weyl_x_integral`, `su2_boltzmann_chordal_cov_canonical_le`, `su2_boltzmann_chordal_lipschitz_quarter_of_c1`, `exists_c1_lip_approx_on_r4`, `su2_boltzmann_chordal_lipschitz_quarter_of_lip`, `su2_boltzmann_tv_measurable_le`)

**Step 2. Single-link Dobrushin, $\beta<2/9$.** Given the other links, one link has law $\mu_V$ with $V$ equal to $\beta$ times the sum of its six staples, so it moves by at most $\beta/4$ per unit change of each of the $18$ neighbouring links. The Dobrushin row sum is $9\beta/2<1$, which gives exponential decay of covariances at rate $-\log(9\beta/2)$; one sweep of single-link updates turns a bounded measurable observable into a Lipschitz one. Comparing boxes gives the infinite-volume limit, reflection positivity carries over, and the decay gives the transfer gap. (`singleLinkCond_wilsonWeightedAction4_eq_su2Expect`, `singleLinkCond_wilsonWeightedAction4_chordalLip`, `singleLink_dobrushin_chordal_cov_exp_decay`, `single_sweep_regularize_chordalLip`, `wilson4D_chordal_decay_2_9`, `wilson4D_measurable_decay_2_9`, `wilsonPeriodic_cube_comparison_2_9`, `wilson4D_infinite_volume_exists_2_9`, `wilson4DInfiniteOS_2_9`, `wilson4D_transfer_gap_below_two_ninths`)

**Step 3. Temporal gauge, $\beta<2/7$.** On the periodic torus the Haar integral reduces exactly to an integral in temporal gauge. There a bulk link interacts with at most $14$ others, so the Dobrushin row sum is $7\beta/2<1$. (`integral_configHaar4_eq_temporalGauge`, `wilsonPartition4_eq_temporalGaugePartition`, `wilsonExpect4_eq_temporalGaugeExpect`, `wilsonCov4_eq_temporalGaugeCov`, `tempBulk_incident_plaq_link_sum_le_14`, `wilsonPeriodic_tempCube_comparison_2_7`, `wilson_P_le_2_7`, `wilson_strong_coupling_pressure_2_7`)

**Step 4. Plaquette blocks, $\beta\le31/100$.** In temporal gauge, update the four links of a spatial plaquette together. Integrating out three of them bounds the marginal of the fourth; a joint sensitivity bound holds for every observable of the four links that is Lipschitz in each, with no additivity assumption. With at most $11$ external links per block and staple norm at most $5\beta$, the block Dobrushin load is at most $0.995$ for $0<\beta\le31/100$, proved by monotonicity and rational bounds at the endpoints. (`plaq_marginal_ratio_le`, `plaq4_nonadditive_sensitivity_le`, `plaqNonAddLoadL2_temporal_lt`, `block_dobrushin_chordal_boundary_comparison`, `block_dobrushin_chordal_cov_exp_decay`, `blockCond_wilsonTempAction4_chordalLip`)

**Step 5. Mean plaquette in different time extents.** The block decay compares the mean plaquette of an $L^3\times T$ torus with that of a temporal slab of width $K$, with error $8\cdot0.995^{K-1}$. So tori with time extents $T_1,T_2\ge2K+4$ differ by at most $16\cdot0.995^{K-1}$. (`wilsonPeriodic_tempSlab_comparison_31_100`, `meanRect_diff_31_100`)

**Step 6. The free energy defect.** The defect $2\log Z_{3t,t}-\log Z_{3t,2t}$ between time extents $t$ and $2t$ on the spatial torus of size $3t$ is an integral over $\beta$ of differences of mean plaquettes, so by Step 5 it is at most $`324\,t^4\cdot16\beta\cdot0.995^{\lfloor(t-4)/2\rfloor-1}`$, which tends to $0$. Hence it is at most $1/1000$ for all $t\ge t_0$. (`rectDefect_le_31_100`, `wilson_strong_coupling_defect_31_100`)

**Step 7. From the defect to the gap.** The core library shows that a defect at most $1/1000$ at time extent $t$ gives a transfer gap $\log(125/98)/t$ per time step for every spatial size $n\ge3t$, and the same bound on each nontrivial flux sector. $\qquad\blacksquare$ (`wilson_transferGap_of_defect`, `wilson_fluxSectorGap_of_defect`, `wilson_volume_gap_31_100`, `wilson_fluxSector_gap_31_100`)

The same route with Steps 2 and 3 gives the gaps for $\beta<2/9$ and $\beta<2/7$. (`wilson_volume_gap_2_9`, `wilson_fluxSector_gap_2_9`, `wilson_volume_gap_2_7`, `wilson_fluxSector_gap_2_7`)

## Lean

| File | Content |
|---|---|
| [StrongCouplingGap.lean](lean/StrongCouplingGap.lean) | The library root |
| [SU2W1Lipschitz.lean](lean/StrongCouplingGap/SU2W1Lipschitz.lean) | The transport bound $L/4$ and the total variation bound on SU(2) |
| [TemporalGauge.lean](lean/StrongCouplingGap/TemporalGauge.lean) | Temporal gauge, neighbour counts, single-link and block Dobrushin estimates |
| [SingleLinkGap.lean](lean/StrongCouplingGap/SingleLinkGap.lean) | Decay, infinite volume and gaps for $\beta<2/9$ and $\beta<2/7$ |
| [PlaquetteMarginal.lean](lean/StrongCouplingGap/PlaquetteMarginal.lean) | The marginal of one link of a plaquette |
| [PlaquetteKernel.lean](lean/StrongCouplingGap/PlaquetteKernel.lean) | Sensitivity of non-additive plaquette observables |
| [PlaquetteCertificate.lean](lean/StrongCouplingGap/PlaquetteCertificate.lean) | The block load is at most $0.995$ for $\beta\le31/100$ |
| [PlaquetteBlockGap.lean](lean/StrongCouplingGap/PlaquetteBlockGap.lean) | Slab comparison, the defect and the gaps for $\beta\le31/100$ |
