# SU(2) Wilson transfer gap above the U(1) transition, conditional on an interval certificate

Four-dimensional compact U(1) lattice gauge theory has a deconfining transition near $\beta\approx1.0111$ in the Wilson normalization and is massless at large $\beta$ (Guth; Fröhlich and Spencer), so a mass gap for SU(2) at $\beta>1.0111$ cannot come from a method that ignores the gauge group; this folder reduces such a gap for pure SU(2) Wilson theory to one numerical inequality and checks that inequality by computer.

The action is $S=\beta\sum_p\tfrac12\operatorname{Tr}U_p$ on $\mathbb Z^4$. Space is the torus $(\mathbb Z/n)^3$, and $T_{n,\beta}$ is the transfer matrix on gauge-invariant states (`wilsonPhysTransfer`). $T_{n,\beta}$ has a gap $m$ at time spacing $a$ if it is symmetric, nonnegative, has a normalized top eigenvector, and its restriction to the orthogonal complement of that vector has norm at most $\lambda_0e^{-am}$ (`TransferGap`). The lattice is covered by overlapping blocks $[0,3]^4$ with stride $3$; shared boundary cells are grouped by codimension into corners $K_4$, edges $K_3$ and faces $K_2$, each with a credit $c_4,c_3,c_2$, and $a_{\mathrm{KP}}=1/5000$.

**Theorem (conditional).** Let $\beta\in\{51/50,\ 513/500,\ 209/200\}$, with the credits fixed for that $\beta$, and $t=600000$. Suppose the stride-3 polymer representation of the Wilson partition function satisfies the typed Kotecký–Preiss contraction inequality
$$
\sum_{\gamma\ni x}|w(\gamma)|\,e^{\sum_{y\in\gamma}(c(y)+a_{\mathrm{KP}})}\le\rho_{\max}\big(e^{c(x)}-1\big),\qquad\rho_{\max}\le1,
$$
at every vertex $x$ (`Stride3PolymerRep`). Then for every $n\ge9t$ and every $a>0$, $T_{n,\beta}$ has a gap
$$
m=\frac{\log(125/98)}{3t\,a},
$$
and the same bound holds on every nontrivial centre flux sector. (`wilson_102_transferGap_of_stride3_rep`, `wilson_1026_transferGap_of_stride3_rep`, `wilson_1045_transferGap_of_stride3_rep`)

At $\beta=51/50$ the polymer representation is built in Lean from an exact Mayer expansion, so the only hypothesis is the contraction inequality for the explicit Mayer weights. (`concreteStride3PolymerRep`, `wilson_102_transferGap_of_mayer_contraction`)

For $\beta=57/50$ the same conclusion holds with blocks replaced by periodic slabs $\mathbb Z_L^2\times[0,1]^2$, all of whose boundary cells are faces, $t=280000$, $n\ge192t$ and $m=\log(125/98)/(64t\,a)$. (`wilson_114_slab2x2_transferGap_of_rep`, `su2_114_slab2x2_complete_bridge`)

The contraction inequality itself is not checked in Lean. It is verified by interval computations: Python with `mpmath.iv` and 128-bit MPFR, C with ARM64 hardware directed rounding, and exact rational Wigner $6j$ symbols, in the external library `ymcore` ([beta_cert.py](../../ymcore/python/ymcore/beta_cert.py), [slab_cert.py](../../ymcore/python/ymcore/slab_cert.py)) and in [certify_1026.py](certify_1026.py), [certify_scan.py](certify_scan.py) and the standalone verifier [verify_certificate.py](verifier/verify_certificate.py) with [iv_kernel.c](verifier/iv_kernel.c) and the witness [witness_102.json](verifier/witness_102.json). The outputs are recorded in [certificate_102.json](certificate_102.json), [certificate_1022.json](certificate_1022.json), [certificate_1026.json](certificate_1026.json), [certificate_1045.json](certificate_1045.json) and [certificate_slab_114.json](certificate_slab_114.json); [verify.sh](verify.sh) runs the checks. The value $\beta_c^{U(1)}\approx1.0111$ is taken from the literature; Lean only checks $51/50>1.011133$.

Analyticity of the free energy is proved only as an abstract polymer statement and is not instantiated for the Wilson theory. Nothing is proved about the continuum limit, about $\beta\ge57/50$ without a new certificate, or about $\beta=2$, which needs a coarse-grained certificate (`Beta2CoarseKPMarginalCert`) that is not supplied.

## Proof

**Step 1. Character expansion.** The Wilson weight expands as $e^{\frac\beta2\operatorname{Tr}U}=\sum_jd_j\,u_j(\beta)\,\chi_j(U)$ up to normalization, with $u_j=I_{2j+1}(\beta)/I_1(\beta)$. Haar integration on $SU(2)$, orthonormality of characters, Clebsch–Gordan products and the corner integral over a tetrahedron are proved in Lean, together with rigorous Bessel enclosures at each $\beta$. (`integral_su2Haar_class_eq_weyl`, `su2Char_orthonormal_haar`, `su2Char_clebsch_gordan`, `su2_wilson_boltzmann_bessel_expansion`, `su2_k4_tetrahedron_fundamental_haar`, `su2_u1_bessel_enclosures_102`)

**Step 2. Mayer expansion.** The action splits over stride-3 boxes, the interior links are integrated out by Fubini, and a Möbius expansion over boundary sites writes the rectangular partition function as a polymer gas. (`wilsonActionRect_eq_sum_boxAction`, `wilsonPartitionRect_eq_integral_prod_boxZtilde`, `localBoxZtilde_div_Zbulk_eq_sum_disjoint`, `concreteStride3PolymerRep`)

**Step 3. From the contraction inequality to a gap.** The typed contraction inequality gives the Kotecký–Preiss condition with margin $a_{\mathrm{KP}}$, a nonvanishing partition function and exponential decay of the polymer cluster sums. (`typed_credit_kp_of_contraction`, `uniform_credit_exp_decay`) Counting typed credits on the torus bounds the defect $2\log Z_t-\log Z_{2t}$ of the rectangular partition function by $1/1000$ at the box scale $3t$. (`sum_typedCredit_torus`, `typed_kp_defect_exp_decay`, `wilson_rectDefect_of_stride3_rep`) The thermal bridge of the Yang–Mills library turns this defect bound into the transfer gap with $e^{-3ta\,m}=98/125$. (`wilson_102_transferGap_of_stride3_rep`)

**Step 4. Estimates behind the contraction inequality.** These are proved in Lean where they are algebraic or combinatorial, and checked numerically otherwise.

- Geometry: the boundary jump graph of $[0,3]^4$ has $176$ vertices, maximum degree $5$, no three-cube, and is bipartite. (`jump_graph_card`, `jump_graph_max_degree`, `jump_graph_q3_free`, `box_bipartite`)
- Characters: $|2k\,\chi_{2k}(\theta)|\le k^2|2\chi_2(\theta)|$ for all $k$ and $\theta$. The earlier guess $\sqrt{3/2}\,k$ for this constant is false, already for $k=2$. (`abs_dim_chi_even_le`, `refutation_sqrt_three_halves`) Pairwise peeling on $S^3$ bounds multi-spin insertions. (`universal_s3_peeling_full`, `p4State_closed_forms`, `p4State_mono`)
- Decoupling: a proper colouring of plaquettes with $7$ colours and Hölder's inequality reduce the interior to single-link problems, and a five-moment linear program bounds the spin weights; its $18$ dual inequalities and $15$ series bounds are proved in the kernel at $\beta=51/50$. (`col4_plaquette_proper`, `holder_decoupling_seven`, `lp_5mom_dual_sound`, `section1_lp5_all18_cert_102`, `section1_sq4_all15_cert_102`)
- Walk propagation: non-backtracking walks on a symmetry-reduced graph of about $1.56$ million orbits are propagated with directed rounding, and Collatz–Wielandt bounds control the tail. Only the spectral lemmas are in Lean. (`collatz_wielandt_pow_bound`, `minkowski_two_case_shift_sound`)
- Recoupling: on corners the squared Wigner $6j$ symbols satisfy $6j^2\le1/2$ unless all spins vanish, which is the non-Abelian suppression; a monotone operator on $12$ components has a post-fixed point, and $5$ core and $37$ audit channels are below $1$. The $6j$ bound and the fixed-point lemma are in Lean; the channel values come from the interval certificate. (`wigner6j_strict_suppression`, `post_fixed_point_le`, `fin_post_fixed_point_le`)

**Step 5. Larger $\beta$.** For $513/500$: sharper character constants, verified for all $945$ splits in the kernel, and an exact enumeration of short cycles with directed rounding. (`sharp_com_t1_cert`, `sharp_com_t2_cert`, `sharp_com_t3_cert`, `sharp_com_universal_k_ge_4_reduction`, `fe_upward_split_upper_bound`) For $209/200$: in a bipartite graph a lexicographic breadth-first spanning tree has no chords at the root or at its first child, and a two-source tree has none at either endpoint; and a Cauchy–Schwarz form of the $S^3$ peeling. (`bfs_zero_root_chord`, `bfs_zero_first_child_chord`, `bfs_two_source_zero_endpoint_chord`, `universal_s3_peeling_full_cs`, `p4StateSharp_mono_all_t`) For $57/50$: the slab has only face cells, a $6$-regular bipartite jump graph, an exact cancellation of the bulk partition function, a periodic $4\times8$ colouring checked by `decide`, and centre parity for SU(2). (`slabVertexFaceCount_eq_two`, `slab_jump_graph_6_regular`, `slab_exact_Z_cancellation`, `slabP8_4x8_coloring_valid`, `su2_z2_center_parity`) $\qquad\blacksquare$

## Controls and limits

- The same contraction scheme fails for U(1): its bare recursion diverges at each $\beta$ considered, and in the slab geometry the U(1) walk radius exceeds $7/2$. (`u1_l4_divergence_at_102`, `u1_l4_divergence_at_1026`, `u1_l4_divergence_at_1045`, `u1_slab_sec2_nb_rho_gt_three_114`, `u1_slab_sec3_bare_divergence_at_114`)
- Keeping the exact SU(2) character weights and multiplicities but replacing every $6j^2$ by $1$ fails for all positive credits $c_4,c_3$. (`abelianized_su2_global_failure_at_102`, `abelianized_su2_global_failure_at_1026`, `abelianized_su2_global_failure_at_1045`, `abelianized_su2_global_failure_at_114`) These controls are statements about the method, not about the U(1) theory itself; they show that the estimate uses non-Abelian recoupling.
- Blocks of side $3$ fail the recoupling step for a geometric reason: their jump graph is bipartite with no edge between two edge cells or two face cells, so edge chains become shorter. (`jump_graph_L3_degree_and_bipartite`) Blocks of side $5$ weaken the walk propagation. Numerically, the side-$4$ single step stops closing between about $\beta=1.027$ and $1.07$ depending on how the sections are coupled; the slab geometry avoids the corner cells that cause this.
- At $\beta=2$ only the U(1) and Abelianized controls, a triangle suppression and a reduction to a coarse-grained certificate are proved. (`wilson_beta2_roadmap_bridge`)

| $\beta$ | core max | audit max | walk ratio | tail radius |
|---|---:|---:|---:|---:|
| $1.020$ | $0.9751$ | $0.9747$ | $0.9966$ | $0.9373$ |
| $1.022$ | $0.9949$ | $0.9922$ | $0.9992$ | $0.9426$ |
| $1.026$ | $0.9927$ | $0.9923$ | $0.9812$ | $0.9478$ |
| $1.045$ | $0.9882$ | $0.9851$ | $0.9401$ | $0.9324$ |

All entries must be below $1$; the values are read from the certificate files. The reference scripts [audit_certificate.py](archive/audit_certificate.py), [certified_scaling.py](archive/certified_scaling.py) and [scaling.py](archive/scaling.py) reproduce the first two rows and the scaling sweep in [scaling_results.json](scaling_results.json).

## Lean

| File | Content |
|---|---|
| [SU2U1Separation.lean](lean/SU2U1Separation.lean) | Library root |
| [SU2Haar.lean](lean/SU2U1Separation/SU2Haar.lean) | Haar integration, characters, Clebsch–Gordan, Bessel expansion of the Wilson weight |
| [Characters.lean](lean/SU2U1Separation/Characters.lean) | Chebyshev characters, Peter–Weyl norm tables, the bound $k^2$ |
| [Peeling.lean](lean/SU2U1Separation/Peeling.lean) | $S^3$ peeling and the four-state recursion |
| [Geometry.lean](lean/SU2U1Separation/Geometry.lean) | Jump graphs of the blocks and post-fixed points |
| [Wigner6j.lean](lean/SU2U1Separation/Wigner6j.lean) | Exact $6j$ values, suppression, Bessel tails, Abelian lower bounds |
| [Certificate.lean](lean/SU2U1Separation/Certificate.lean) | Typed-credit Kotecký–Preiss theorems and the structural facts at $\beta=51/50$ |
| [WilsonBridge.lean](lean/SU2U1Separation/WilsonBridge.lean) | Polymer representation, defect bound and transfer gap at $\beta=51/50$ |
| [Section01.lean](lean/SU2U1Separation/Section01.lean) | Bessel enclosures, Hölder decoupling, colourings and counts |
| [Section1Kernel.lean](lean/SU2U1Separation/Section1Kernel.lean) | Kernel-checked linear program and series bounds |
| [Section2Analytic.lean](lean/SU2U1Separation/Section2Analytic.lean) | Haar $L^2$ bounds, exact Gauss–Chebyshev quadrature, the recursion for all $t\ge2$ |
| [Section23.lean](lean/SU2U1Separation/Section23.lean) | Spectral certificates, corner polynomials, U(1) and Abelianized controls at $\beta=51/50$ |
| [MayerExpansion.lean](lean/SU2U1Separation/MayerExpansion.lean) | Exact Mayer expansion of the rectangular partition function |
| [Beta1026.lean](lean/SU2U1Separation/Beta1026.lean) | Sharp character constants, directed rounding, the case $\beta=513/500$ |
| [Beta1045.lean](lean/SU2U1Separation/Beta1045.lean) | Breadth-first chord theorems, sharp peeling, the case $\beta=209/200$ |
| [Slab2x2.lean](lean/SU2U1Separation/Slab2x2.lean) | Slab geometry and the case $\beta=57/50$ |
| [WilsonBetaTwo.lean](lean/SU2U1Separation/WilsonBetaTwo.lean) | Reductions and controls at $\beta=2$ |
| [Audit.lean](lean/SU2U1Separation/Audit.lean) | Axiom reports |
