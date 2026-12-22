# Haldane's conjecture for integer spin: bootstrap criteria

Haldane's conjecture states that for every integer $S\ge1$ the antiferromagnetic spin-$`S`$ Heisenberg chain $H=\sum_j\mathbf S_j\cdot\mathbf S_{j+1}$ has a spectral gap above its ground state that is bounded below uniformly in the length. This folder proves abstract criteria that turn finite-volume data into a uniform gap, together with finite algebraic checks. It does not prove a gap for any isotropic chain.

Setting. A space–time transfer system consists of numbers $Z(m,b)$ (the log partition function of an $m\times b$ torus), ground energies $E_0(m)$, spatial free energies $c_x(b)$, and ratios $r_\tau(m,i),r_x(b,j)\in[0,1]$ of the transfer matrices in the two directions, with
```math
\sum_ir_\tau(m,i)^b=e^{X_\tau(m,b)}-1,\qquad \sum_jr_x(b,j)^m=e^{X_x(m,b)}-1,
```
where $X_\tau(m,b)=Z(m,b)+bE_0(m)$ and $X_x(m,b)=Z(m,b)-mc_x(b)$. A uniform gap means a bound $r_\tau(m,i)^{b_0}\le q<1$ for all $m\ge m_0$. The four-dimensional analogue has $Z(a,b,d,t)$ for $a\times b\times d$ tori with time extent $t$, symmetric under exchanging any spatial axis with time, as for the Wilson lattice gauge action.

**Proved.**

1. Four-corner inequality: for $m_1<m_2\le m_3$ and any $b_1,b_2$,

   $`\displaystyle X_\tau(m_3,b_1)\le\frac{m_3}{m_2}X_\tau(m_2,b_1)+\frac{b_1}{b_2}\,\frac{m_3-m_2}{m_2-m_1}\Big(\frac{m_1}{m_2}X_\tau(m_2,b_2)+X_x(m_1,b_2)\Big),`$

   and the same with space and time exchanged.
2. Bootstrap criteria. If $X_\tau(m,b_0)\le x_0$ for $m_0\le m\le3m_0$ and $X_x(m_0,b)\le x_0$ for $b_0\le b\le3b_0$, with $x_0\le1/6$, then $r_\tau(m,i)^{b_0}\le\frac{26}5x_0$ for all $m\ge m_0$, and the same in space. With windows up to $4m_0$, $4b_0$ the threshold is $x_0\le1/4$ with constant $\frac{18}5$. For every $x_0<\log2$ there are $s\ge2$ and $q<1$ such that the bound $x_0$ on windows of length $2s$ gives $r^{b_0}\le q$.
3. Single-box criterion. If $`4X_\tau(m_0,b_0)+3b_0\,\delta\le1/4`$ and $`4b_0\,\delta+2X_\tau(m_0,b_0)\le2/5`$ with $\delta=E_0(2m_0)-2E_0(m_0)$, then all ratios in both directions satisfy $r^{b_0}\le9/10$ and $r^{m_0}\le9/10$ beyond $m_0$, $b_0$. A refined version allows the spectral data at $m_0$ to come from a Schur-complement reduction, Temple's bound and a split into finitely many excited states plus a high-temperature tail.
4. Four-dimensional criteria. If $2Z((4t)^3,t)-Z((4t)^3,2t)\le1/10$ for some $t\ge3$, then for every $n\ge4t$ the ratios on $n^3$ satisfy $r^t\le173/190$ and the thermal term decays exponentially in $n$. If $2Z((2t)^3,t)-Z((2t)^3,2t)\le1/1000$ for some $t\ge12$, then for every $n\ge2t$ the ratios satisfy $r^{t+2}\le3125/3192$.
5. Matrix inequalities: a block Schur-complement lower bound, a Courant–Fischer lower bound for the second eigenvalue, monotonicity of $\mathop{\mathrm{Tr}}e^{-\beta H}$ under eigenvalue domination, Temple's lower bound for the ground energy, and a binomial bound for excluded sectors.
6. Finite checks. The spin-1 Takhtajan–Babujian bond $\mathbf S_1\cdot\mathbf S_2-(\mathbf S_1\cdot\mathbf S_2)^2$ is stoquastic after the Marshall rotation, and its reflection matrix is at least the identity; the spin-2 Takhtajan–Babujian bond has reflection spectrum at least $3/2$. The Heisenberg bond energies on total spin $J$ have second difference $+1$, the Takhtajan–Babujian ones $-1/(J(J+1))$. The coupling matrix $(1-\alpha)I+\alpha\mathbf 1\mathbf 1^{\mathsf T}$ of $S$ legs is positive semidefinite exactly when $-1/(S-1)\le\alpha\le1$. A unique positive ground state of a real symmetric matrix is invariant under every permutation commuting with it, and every orthogonal vector has strictly higher energy.
7. A conditional scaling lemma. If a sequence $\rho_k$ with $\rho_0=S/2$ decreases by at least $c_0>0$ per step while above $`\rho_*\ge0`$, and the gap is at least $`\gamma_*2^{-k}`$ once $`\rho_k\le\rho_*`$, then the gap is at least $`\frac{\gamma_*}2e^{-(\log2/c_0)\max(0,S/2-\rho_*)}`$; for $`c_0=\log2/(2\pi)`$ this is $`\frac{\gamma_*}2e^{-\pi S}`$. If $\rho_k$ is constant above $\rho_*$, it never enters the basin.

**Open.**

* The conjecture for every integer $S$. No Lean statement constructs a space–time transfer system for the Heisenberg chain or verifies the window hypotheses of items 2–4 for it, and the hypotheses of item 7 are not established for any chain.
* For the isotropic spin-$`2`$ chain the criteria would need certified data on a box of length about $288$, far beyond exact diagonalization.

## Proof

**Step 1. Power contraction.** For nonnegative $r_i$ and $t_1\le t_2$, $\sum r_i^{t_2}\le(\sum r_i^{t_1})^{t_2/t_1}$. This gives subadditivity of $Z$ in each direction and, with concavity of $E_0$, the Casimir bound $E_0(m)-\frac m{m_0}E_0(m_0)\le(r-1)\big(E_0(2m_0)-2E_0(m_0)\big)$ on $[m_0,rm_0]$. (`transfer_trace_rpow_bound`, `SpinChain2D.subadditive_Z`, `SpinChain2D.ground_energy_casimir_upper`, `SpinChain2D.casimir_full_window_collapse`)

**Step 2. Four corners.** Write $Z(m_3,b_1)$ through the time transfer at $m_2$ and the space transfer at $b_2$, and use power contraction on both. (`SpinChain2D.four_corner_space_grow`, `SpinChain2D.four_corner_time_grow`)

**Step 3. Bootstrap.** Starting from the windows, Step 2 bounds $X_\tau$ on $[m_0,sm_0]$ in terms of $x_0$; the bound reproduces itself on the next window and propagates to all $m\ge m_0$. Rational estimates for $e^x-1$ on $[0,1/6]$ and $[0,1/4]$ give the constants. (`SpinChain2D.dual_4corner_bootstrap_32`, `SpinChain2D.dual_4corner_bootstrap_42`, `SpinChain2D.dual_sharp_log2_ceiling`)

**Step 4. One box.** The Casimir bound of Step 1 replaces the whole window by $X_\tau(m_0,b_0)$ and $\delta$; a gap at one temporal extent contracts the tail at all larger ones. With the matrix inequalities of Step 5 as inputs this gives the refined criterion. (`SpinChain2D.zero_pf_gap_tail_bound`, `SpinChain2D.single_box_4corner_casimir_criterion`, `SpinChain2D.ground_energy_endpoint_casimir`, `SpinChain2D.casimir_k_slope_spatial_bound`, `SpinChain2D.sharp_single_box_4corner_criterion`, `SpinChain2D.schur_rg_m_state_4corner_gap`)

**Step 5. Matrix inequalities.** These are proved for finite real symmetric matrices. (`block_schur_operator_lower_bound`, `local_sum_operator_lower_bound`, `courant_fischer_second_eigenvalue_gap_bound`, `weyl_monotone_thermal_trace_bound`, `ising_trash_sector_trace_bound`, `dyadic_schur_rg_composition`, `temple_ground_energy_lower_bound`, `weyl_excited_m_state_tail_bound`, `weyl_excited_thermal_excess_bound`)

**Step 6. Four dimensions.** Steps 1–3 applied axis by axis to the four-dimensional data, with a rational dilation step $s=4/3$ for the $(2t)^3$ box. (`tori_thermal_power`, `tori_4corner_grow_first`, `tori_4corner_window_42`, `tori_4corner_criterion_42`, `tori_thermal_rpow`, `tori_endpoint_casimir`, `tori_asymmetric_2t_box_criterion`)

**Step 7. Finite checks.** The matrix statements are checked entry by entry; the bond energies come from $\mathbf S_1\cdot\mathbf S_2=\frac12\big(J(J+1)-2S(S+1)\big)$. The scaling lemma counts the steps needed to reach the basin. $\qquad\blacksquare$ (`takhtajan_babujian_exact_stoquastic`, `takhtajan_babujian_exact_rp_pd`, `spin2_takhtajan_babujian_polynomial_and_rp_spectrum`, `heisenberg_bond_strict_convex_all_S`, `takhtajan_babujian_bond_strict_concave_all_S`, `heisenberg_aklt_dominance_all_S`, `integer_spin_d2_parity_iff`, `s_leg_coupling_psd_iff`, `perron_frobenius_symmetry_locking`, `haldane_o3_multiscale_stiffness_af_scaling`, `xxz_s1_frozen_stiffness_no_af_exit`)

## Numerical evaluation

The script [verify_numerics.py](experiments/verify_numerics.py) evaluates the criteria with floating-point exact diagonalization, Lanczos and matrix product states. For the spin-$`2`$ chain with single-ion anisotropy, $H=\sum\mathbf S_j\cdot\mathbf S_{j+1}+D\sum(S^z_j)^2$, the refined criterion of item 3 evaluates to $0.71$ at $D=8$ from data at $L_0=12$, below the threshold $1$. For the isotropic spin-$`2`$ chain at $L=8$ a Schur reduction recovers about $`80\%`$ of the exact gap. These numbers are not interval-certified, and their use also assumes that the chain gives a space–time transfer system, which is not proved here. The script [verify.sh](verify.sh) builds and audits the Lean library.

## Lean

| File | Content |
|---|---|
| [HaldaneFull.lean](lean/HaldaneFull.lean) | The library root |
| [CrossAxisBootstrap.lean](lean/HaldaneFull/CrossAxisBootstrap.lean) | Power contraction, four-corner inequality, bootstrap and single-box criteria |
| [D2TwistedBootstrap.lean](lean/HaldaneFull/D2TwistedBootstrap.lean) | Casimir bounds, direct sums of transfer systems, the refined single-box criterion |
| [CornerUpgrade.lean](lean/HaldaneFull/CornerUpgrade.lean) | The four-dimensional criteria |
| [SchurRGThermal.lean](lean/HaldaneFull/SchurRGThermal.lean) | Schur complement, Courant–Fischer, Weyl and Temple bounds |
| [SLegLadder.lean](lean/HaldaneFull/SLegLadder.lean) | Coupling matrices of $S$-leg ladders and Perron–Frobenius symmetry |
| [NegativeControls.lean](lean/HaldaneFull/NegativeControls.lean) | The spin-1 Takhtajan–Babujian bond and anisotropic ladders |
| [IntegerSpinGeometry.lean](lean/HaldaneFull/IntegerSpinGeometry.lean) | Bond energies for all $S$, the spin-2 Takhtajan–Babujian bond, the scaling lemma |
