# Three-dimensional decimation for 4D SU(2) Wilson theory at β = 1.40, 1.45, 1.50

The question is whether the four-dimensional SU(2) Wilson lattice gauge theory has a transfer-matrix gap, uniform in the volume, at the couplings $\beta=1.40,1.45,1.50$. The method eliminates one lattice axis and bounds the remaining three-dimensional expansion in three layers. See the [ledger](../../docs/ym/ledger.md) for the other couplings.

**Status.** This folder does not prove a gap at these couplings. Lean proves the gap from a [certificate object](lean/Decimation3D/Certificates.lean) that nobody has constructed. Three things are missing.

1. **Layer 1 is an estimate.** `certify_layer1` in [certify.py](certify.py) takes a maximum over $h$ at six points, bins one integral with no error bound, and covers higher spins with a hand-set factor $1.05$. Its last step, the eigenvalue bound, is rigorous for the matrix it receives. At $\beta=1.5$ it gives $0.957$, which must stay below $1$.
2. **The expansion is an input.** The certificate object contains the polymer representation of the partition function. At $\beta=1.02$ the corresponding representation [is built in Lean](../ym-su2-u1-separation/lean/SU2U1Separation/MayerExpansion.lean). Here it is not.
3. **The link is unwritten.** No argument in this folder shows that three layer values below $1$ give that representation.

**Result.** Lean proves the following. Let $\beta\in\{7/5,\,29/20,\,3/2\}$.

1. *Odd-slice factorization.* For every spatial box, integrating out one time slice of the Wilson transfer kernel gives
$$
\int K_\beta(x,y)\,K_\beta(y,z)\,dy=e^{\beta(\frac12S(x)+\frac12S(z))}\,K^{\mathrm{slab}}_\beta(x,z),
$$
where $S$ is the spatial plaquette action and $K^{\mathrm{slab}}_\beta$ is a gauge-invariant, symmetric, strictly positive slab kernel. The partition function with two time steps is the trace of the slab kernel, and the external field of a link satisfies $|h|\le2$. (`wilsonKernel_two_step_eq_slab`, `wilsonPartitionRect_two_eq_slab_trace`, `su2_ext_field_norm_le_two`)
2. *Geometry.* The half-open cube $[0,3)^3$ has 81 owned plaquettes and 99 active boundary links with pairwise plaquette-disjoint blocks. The directed boundary skeleton has an exact equitable quotient with six orbits. The cubic box graph is bipartite, every vertex has at most three boundary directions, and breadth-first search has no chords. (`halfOpen3D_geometry_cert`, `halfOpen3D_layer2_vertex_cert`, `skel2D_equitable_quotient_cert`, `box3D_K4_free`, `box3D_bfs_zero_chords`)
3. *One-link convolution.* Convolving SU(2) Wilson link weights at $\beta_1$ and $\beta_2$ against Haar measure multiplies the normalized character coefficients, $u_j(\beta_1)u_j(\beta_2)$. The center element $-1$ acts on characters by parity, and the tilted link variance is at most $\frac12$. (`su2_wilson_conv_haar_exact`, `su2_wilson_conv_ratio_eq_mul`, `su2_center_negOne_char_parity`, `tilted_su2_link_variance_le_half`)
4. *Layer 2 comparison.* On the six-orbit quotient of the boundary skeleton, the operator with SU(2) link weights contracts an explicit positive vector by $0.77$, $0.81$, $0.84$ at $\beta=1.40,1.45,1.50$, while the operator with U(1) weights expands an explicit positive vector by $1.86$, $1.92$, $1.97$. The weights are built from Bessel ratios with rigorous enclosures. (`layer2_2d_skeleton_su2_vs_u1_140`, `layer2_2d_skeleton_su2_vs_u1_145`, `layer2_2d_skeleton_su2_vs_u1_150`)
5. *Conditional gap.* For $\beta\ge0$, a certificate `Decimation3DExternalCert β` implies that for every $n\ge2st$ the physical transfer matrix on the spatial torus of side $n$ has gap at least $\log2/(st\,a)$ in time units $a$, also in every nontrivial flux sector. (`wilson_decimation_transferGap_of_cert`, `su2_3d_decimation_complete_140`, `su2_3d_decimation_complete_145`, `su2_3d_decimation_complete_150`)

The certificate consists of integers $s\ge2$, $t\ge3$, two polymer systems with Kotecký–Preiss margins whose cluster expansions represent $\log Z$ on the boxes of side $2st$ with time extents $t$ and $2t$, a number $0<x_{\max}<\log2$ with $(2s-1)^3(e^{x_{\max}}-1)^s\le x_{\max}/2$, agreement of the two cluster sums below a wrapping size, and a clearing inequality. Items 1–4 do not produce this object.

## Proof

**Step 1. Factorization.** Write the time-$1$ kernel as the exponential of half the spatial action at both ends times the temporal plaquette weights. Integrating the middle slice against the product Haar measure gives the slab kernel. Gauge invariance follows because Haar measure is invariant under the gauge action, and positivity because the integrand is positive. (`wilsonKernel_two_step_eq_slab`, `oddSliceZ_gauge_diag`, `twoStepSlabKernel_pos`)

**Step 2. Geometry.** All combinatorial statements about the cube and the skeleton are finite checks evaluated by `decide`. (`halfOpen3D_geometry_cert`, `skel2D_equitable_quotient_cert`)

**Step 3. Convolution.** Expand both link weights in SU(2) characters. Orthogonality of characters under Haar measure gives the product of coefficients. (`su2_wilson_conv_ratio_eq_mul`)

**Step 4. Layer 2.** The weights are products of ratios $I_{j+1}/I_1$ of modified Bessel functions, enclosed in rational intervals. For an explicit positive vector $v$, a componentwise inequality $Tv\le\rho v$ for the nonnegative operator $T$ iterates to $T^nv\le\rho^nv$, and similarly from below. (`bessel_enclosures_140`, `layer2_multiples_140`, `skel2D_cw_upper_pow`, `skel2D_cw_lower_pow`)

**Step 5. Conditional gap.** The certificate gives the cluster expansions on the two boxes. Their difference bounds the two-box defect by $x_{\max}$, and the contraction inequality turns this into the transfer-matrix gap on every larger torus. (`wilson_transferGap_of_coarse_kp_marginal` in [WilsonBetaTwo.lean](../ym-su2-u1-separation/lean/SU2U1Separation/WilsonBetaTwo.lean), `wilson_decimation_transferGap_of_cert`)

## Computed values

[certify.py](certify.py) computes the three layers deterministically and writes [certificate_140.json](certificate_140.json), [certificate_145.json](certificate_145.json) and [certificate_150.json](certificate_150.json). Layers 2 and 3 use directed rounding in the steps checked so far. Layer 1 is a floating-point estimate.

| $\beta$ | Stride | $\beta_{\mathrm{eff}}$ upper bound | Layer 1, closed / pair | Layer 2, SU(2) | Layer 3, tail | Layer 3, core maximum |
|---|---:|---:|---:|---:|---:|---:|
| 7/5 | 3 | 1.4495 | 0.7724 / 0.8077 | 0.7623 | 0.7144 | 0.6701 |
| 29/20 | 3 | 1.5132 | 0.8151 / 0.8803 | 0.8002 | 0.7578 | 0.8333 |
| 3/2 | 4 | 1.5824 | 0.8585 / 0.9572 | 0.8378 | 0.8390 | 0.9847 |

## Controls

The same bounds must fail for abelian models on the same geometry. Lean checks the following. (`u1_l4_divergence_at_140`, `abelianized_su2_global_failure_at_140`, `su2_vs_abelian_3d_bare_140` and the analogues at 1.45 and 1.50)

| Control | $\beta=1.40$ | $\beta=1.45$ | $\beta=1.50$ |
|---|---|---|---|
| 4D U(1) bare recursion | diverges | diverges | diverges |
| 4D abelianized SU(2), all $c_4,c_3>0$ | some observable $>1$ | some observable $>1$ | some observable $>1$ |
| Layer 2, U(1) on the skeleton | $\ge1.86$ | $\ge1.92$ | $\ge1.97$ |
| Layer 2, SU(2) on the skeleton | $\le0.77$ | $\le0.81$ | $\le0.84$ |
| 3D abelianized bare quantity | $>1.02$ | $>1.31$ | $>1.58$ |

In three dimensions the SU(2) bare recursion stays below explicit bounds at all three couplings, while the abelianized one exceeds $1$.

## Lean

| File | Content |
|---|---|
| [OddSliceFactorization.lean](lean/Decimation3D/OddSliceFactorization.lean) | The odd-slice factorization, gauge invariance, symmetry, positivity, trace formula, field bound |
| [HalfOpenGeometry.lean](lean/Decimation3D/HalfOpenGeometry.lean) | Finite geometry of the half-open cube, the boundary skeleton and the box graph |
| [LinkConvolution.lean](lean/Decimation3D/LinkConvolution.lean) | One-link convolution, center parity, tilted variance, power bounds for the quotient operator |
| [Certificates.lean](lean/Decimation3D/Certificates.lean) | Bessel enclosures, Layer 2 comparison, controls, the certificate object and the conditional gap |
| [Decimation3D.lean](lean/Decimation3D.lean) | Root module |
| [Audit.lean](lean/Decimation3D/Audit.lean) | Axiom reports |
