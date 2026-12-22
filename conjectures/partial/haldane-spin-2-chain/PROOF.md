# Transfer-matrix bootstraps for the spin-2 Haldane chain

Haldane's conjecture predicts that the antiferromagnetic Heisenberg chain $H=\sum_i\mathbf S_i\cdot\mathbf S_{i+1}$ of integer spin $S$ has a spectral gap above its ground state, uniformly in the length. The spin-1 case was proved in 2026 with a space-time purity bootstrap. For $S=2$ the gap is small (numerically about $0.088$, with correlation length about $50$) and the question is open. This folder proves general bootstrap and strain inequalities aimed at that case; it does not prove the spin-2 gap.

**Proved.**

1. Log-convexity of transfer traces. If $e^{Z(t)-tc}-1=\sum_ir_i^t$ with $r_i\in[0,1]$, then $Z$ is convex in $t$, and $\sum_ir_i^{st}\le\big(\sum_ir_i^t\big)^s$.
2. A two-dimensional bootstrap. For a family $Z(m,b)$ with transfer-matrix representations in both directions, the defects $X_\tau(m,b)=Z(m,b)+bE_0(m)$ and $`X_x(m,b)=Z(m,b)-m\,c_x(b)`$ satisfy sharpened growth inequalities, $E_0$ is concave with $E_0(2m)\ge2E_0(m)$, and: if $X_\tau(m,b_0)\le x_0$ for $m_0\le m\le3m_0$ and $X_x(m_0,b)\le x_0$ for $b_0\le b\le3b_0$, with $x_0\le1/9$, then all transfer ratios satisfy $r^{b_0}\le8x_0$ in both directions for all larger sizes. This is a gap uniform in the size.
3. Four-dimensional tori. For a partition function on tori with transfer-matrix representations and axis symmetry, a purity defect $\Psi=2Z(3t,3t,3t,t)-Z(3t,3t,3t,2t)\le1/35$ gives transfer ratios $r^t\le22/23$ on every $n^3$ torus with $n\ge3t$; and $\Psi\le1/1000$ gives $r^t\le34/1000$, against $98/125$ in [Thermal.lean](../../../yang-mills/quantum/lean/Gromov/Quantum/Thermal.lean).
4. Strain identities for smooth families of Hermitian operators and for stoquastic matrices.
5. Odd-slab estimates for Euclidean correlation functions with positive energies.

**Open.** The spin-2 gap. Lean does not show that the spin-2 chain gives a family as in item 2, and the small-size inputs of the bootstrap are not verified. At the isotropic point the correlation length is about $50$, far beyond exact diagonalization; the gapless spin-$`3/2`$ chain has finite-size gaps of the same size at small lengths, so small-size data alone cannot separate the two.

## Proof

**Step 1. Hölder.** For $t_1<t_2<t_3$ write $t_2$ as a convex combination of $t_1,t_3$ and apply Hölder's inequality to $1+\sum_ir_i^{t}$; this gives convexity of $Z$ (`transfer_trace_log_convex`). Since $r_i^t\le\sum_jr_j^t$, the power bound follows (`transfer_trace_power_bound`). With $\phi_s(x)=\log(1+(e^x-1)^s)$, a defect $2x-\phi_2(x)\le\Psi<\log2$ bounds $x$ by the corresponding root (`purity_defect_invert`).

**Step 2. Two directions.** Applying Step 1 in time at fixed length and dividing by $b\to\infty$ gives concavity of $E_0$ and $E_0(2m)\ge2E_0(m)$; in space it gives convexity of $c_x$ (`ground_energy_concave`, `ground_energy_doubling_ge`, `spatial_top_convex`). Interpolating along each axis gives growth inequalities that mix the two defects (`dual_space_grow`, `dual_time_grow`). At doubled length the spatial defect is bounded by the Casimir shift $`b\,(E_0(2m_0)-2E_0(m_0))`$ plus twice a temporal defect (`casimir_spatial_window_bound`). For $0\le x\le1/9$ one has $7\phi_2(x)\le8x^2$, so squaring before growing closes the induction from the windows $[m_0,3m_0]$ and $[b_0,3b_0]$. $\qquad\blacksquare$ (`dual_post_squaring_bootstrap_32`)

**Step 3. Tori.** Along each spatial axis the defect is convex, which sharpens slice growth (`tori_top_convex`, `tori_convex_slice_grow_first`). Growing from $3t$ to $n\le6t$ in three axes costs a factor $4^3=64$, applied after squaring in time: $`X(n,n,n,2t)\le64\,\phi_2(X(3t,3t,3t,t))`$ (`tori_post_square_window_32`). Combined with Step 1 this gives the two criteria in item 3. $\qquad\blacksquare$ (`tori_post_squaring_criterion_32`, `tori_sharpened_gap_at_old_threshold`)

**Step 4. Strain.** Let $H(\lambda)$ be Hermitian with unit eigenvector branches $\psi_0,\psi_1$ and put $R_A=H'+i[A,H]-E_0'$. Then $\langle\psi,i[A,H]\psi\rangle=0$ on eigenvectors; $\mathrm{Re}\langle\psi_0,R_A\psi_0\rangle=0$ and the derivative of $E_1-E_0$ is $\mathrm{Re}\langle\psi_1,R_A\psi_1\rangle$; $R_A\psi_0=0$ if and only if $(H-E_0)(\psi_0'+iA\psi_0)=0$; and $R_A\psi_0$ does not change when $A$ is replaced by $A+W$ with $W\psi_0\in\mathbb C\psi_0$. (`commutator_eigen_expectation_zero`, `quantum_dressed_strain_identity`, `quantum_continuity_iff_vacuum_annihilation`, `quantum_strain_gauge_freedom`) If $\Delta'\ge-c\Delta$ on $[\lambda_1,\lambda_2]$ then $\Delta(\lambda_2)\ge\Delta(\lambda_1)e^{-\int c}$; one-sided envelope bounds hold at level crossings (`quantum_one_sided_strain_gap_bound`, `quantum_envelope_strain_bounds`). An integration by parts relates a flow weight $W$ with $W(0)=1$, $W(T)=0$ to its density (`quantum_iwf_eigenbasis_telescoping`). For a matrix with nonpositive symmetric off-diagonal part $-W$ and ground state $\Omega$,
```math
\langle h\Omega,(H-E_0)h\Omega\rangle=\tfrac12\sum_{x,y}W_{xy}\Omega_x\Omega_y(h_x-h_y)^2,
```
and the derivative of the gap along a perturbation has a matching Doob form (`discrete_doob_dirichlet_eq`, `discrete_doob_strain_identity`). These extend [Strain.lean](../../../yang-mills/lean/MassGap/Compensation/Strain.lean) and [NonlocalStrain.lean](../../../yang-mills/lean/MassGap/ScaleAnomaly/NonlocalStrain.lean) to complex Hilbert spaces.

**Step 5. Spin-2 bonds and odd slabs.** With bond eigenvalues $e_J=J(J+1)/2-6$ for total spin $J=0,\dots,4$ and weights $p_J$ summing to $1$,
```math
\sum_Je_Jp_J+3=(3p_3+7p_4)-(3p_0+2p_1),\qquad \sum_Je_Jp_J+6=p_1+3p_2+6p_3+10p_4 ,
```
which is the expectation form of $\mathbf S_1\cdot\mathbf S_2+3=3P^{(3)}+7P^{(4)}-3P^{(0)}-2P^{(1)}$ (`spin2_aklt_projector_decomposition`). The weight $w(h,E)=E^2e^{-2hE}/(1-e^{-2hE})$ is positive, decreasing in $h$ and tends to $0$ as $E\to\infty$; the associated Gram forms shrink as $h$ grows; Cauchy–Schwarz bounds the squared response by the drop of the correlation over a slab of width $h$ times the Gram form; and if such drops recur with ratio $\eta$, the correlation decays like $(1+\eta)^{-n}$. (`conditional_odd_slab_weight_properties`, `spin_odd_slab_gram_shrink`, `spin_odd_slab_dgtg_drop_bound`, `spin_odd_slab_orbit_gap_bound`)

## Numerical checks

[verify_numerics.py](experiments/verify_numerics.py) checks in floating point:

1. the operator identities $\mathbf S_1\cdot\mathbf S_2+3=3P^{(3)}+7P^{(4)}-3P^{(0)}-2P^{(1)}$ and $\mathbf S_1\cdot\mathbf S_2+6=P^{(1)}+3P^{(2)}+6P^{(3)}+10P^{(4)}$ on the $25$-dimensional two-site space;
2. the Doob identities of Step 4 for the Marshall-rotated spin-2 chain with single-ion term $D\sum(S^z_i)^2$, $D=2$, length $4$;
3. the critical defects for the post-squaring window with growth ratio $r$ and power $s$:

| $(r,s)$ | $x_{\mathrm{crit}}$ | $\Psi_{\mathrm{crit}}$ |
|---|---:|---:|
| $(3,2)$ | $0.015388$ | $0.030535$ |
| $(4,2)$ | $0.035756$ | $0.070188$ |
| $(6,2)$ | $0.060350$ | $0.116838$ |
| $(8,3)$ | $0.107168$ | $0.201621$ |

Lean proves the case $(3,2)$ with the rational threshold $1/35\approx0.0286$; the other rows are numerical.

## Lean

| File | Content |
|---|---|
| [ConvexPurityBootstrap.lean](lean/HaldaneSpinTwo/ConvexPurityBootstrap.lean) | Log-convexity, the two-dimensional bootstrap and the torus criteria |
| [QuantumStrain.lean](lean/HaldaneSpinTwo/QuantumStrain.lean) | Dressed strain, gauge freedom, envelope bounds and Doob identities |
| [OddSlabSpin.lean](lean/HaldaneSpinTwo/OddSlabSpin.lean) | Spin-2 bond identities and odd-slab estimates |
| [HaldaneSpinTwo.lean](lean/HaldaneSpinTwo.lean) | Library root |

The torus structure and the earlier criteria are in [Thermal.lean](../../../yang-mills/quantum/lean/Gromov/Quantum/Thermal.lean) and [ThermalSharp.lean](../../../yang-mills/quantum/lean/Gromov/Quantum/ThermalSharp.lean). [verify.sh](verify.sh) builds the library and runs the repository checks.
