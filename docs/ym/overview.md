# Yang–Mills geometry and transfer estimates

This note covers the classical, two-dimensional and fixed-lattice results in [ym_mass_gap](../../ym/lean/ym_mass_gap.lean). See the [project catalogue](../../ym/README.md) for the continuum construction, the gap criteria and their open inputs.

We study how fast a centered observable loses its correlation with a time translate. The [four-dimensional Wilson theorem](../../ym/lean/ym_mass_gap/lattice/wilson4_d.lean) gives a bound in lattice units. The [Clay problem](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf#page=6) asks for a nontrivial quantum field theory on $\mathbb R^4$ with the requisite axioms and a positive spectral gap for every compact simple gauge group. That problem remains open here.

The [route from geometric bending to quantum stress](bending/results.md) includes conditional spectral bounds, a finite-data obstruction and a separate fixed-spacing Hamiltonian calculation for three colors. [Formal scope and reproducibility](bending/three.md) are recorded separately.

## What we can prove

- **Classical fields.** We prove generic all-points infinitesimal irreducibility and Gauss-law gluing for $SU(2)$ on $\mathbb R^n$ for $n\ge3$. We give an $\mathfrak{su}(3)$ example, bounds on correction costs near reducible connections, a BPST instanton calculation and identities for the one-loop running coupling. Positivity for a classical covariant derivative and quantum spectral estimates concern different operators.
- **Two-dimensional cylinder.** For the [character system](../../ym/lean/ym_mass_gap/quantum/ym2_d.lean) the gap is $3g^2 L/8$. The first nonconstant character attains this rate.
- **Four-dimensional Wilson lattice.** We prove reflection positivity in the stated finite geometries. For $0<\beta<1/72$, periodic and open expectations converge to the same limit on bounded local observables. On the resulting gauge-invariant Osterwalder–Schrader (OS) space, `wilson4D_strong_coupling_mass_gap` proves, for $v\perp\Omega$,

$$
\langle v,Tv\rangle\le 72\beta\,\lVert v\rVert^2.
$$

This gives a lower bound $-\log(72\beta)$ on a one-step decay rate. Sharpness is undetermined.

The [centered spatial plaquette](../../ym/lean/ym_mass_gap/lattice/excitation.lean) on the reflection plane gives an explicit state $\psi\perp\Omega$ with $\lVert\psi\rVert^2\ge e^{-12\beta}/4$ on that whole interval. For $0<\beta<\beta_*$, with [an explicit smaller threshold](../../ym/lean/ym_mass_gap/lattice/excitation/one_step.lean#L2247), we also have

$$
\frac{\beta^4}{4096}\le\langle\psi,T\psi\rangle\le72\beta\lVert\psi\rVert^2.
$$

The distinction matters. In the $\beta=0$ system the state has squared norm $1/4$ and $T\psi=0$. Even a positive one-step correlation at a fixed coupling in the interval above is compatible with loss of all signal at a fixed positive physical time under the scaling assumptions below.

- **Diagonal character model.** We choose $a_k=-\log u_1(\beta_k)/\Delta$ with $\beta_k=k+1$ and a prescribed $\Delta>0$. We prove convergence to a character semigroup at that scale. The recursion $u_m^{4^k}$ decays for fixed $\beta$ and $m>0$. A derivation of this recursion from blocking the four-dimensional Wilson measure is missing.

## What does the crossover hypothesis buy us?

In [`UniformRGCrossover4D`](../../ym/lean/ym_mass_gap/lattice/mass_gap_transfer.lean), we can choose the approximating OS systems and the observable maps. The [converse](crossover.md) shows that for positive parameters, existence of this data is equivalent to the requested exponential bound on the given system. We can simply sample that very system. The two group specializations set a scalar coefficient. Neither fixes a gauge measure.

[`HasContinuousGap`](../../ym/lean/ym_mass_gap/defs.lean) permits a semigroup that annihilates every excited vector immediately after time zero. We need an independent Wilson construction, nonzero limiting fluctuations, continuity at zero, uniform estimates in physical units and the remaining field theory axioms. Our [research plan](../plan/program.md) separates these tests.

## A necessary scaling condition

If one non-vacuum correlation survives at positive time, [our scaling test](../../ym/lean/ym_mass_gap/lattice/survival.lean) bounds every certified one-step rate by $C a_k$ eventually, assuming convergence of the specified two-point forms. Within the Wilson interval above, this forces $\beta_k\to1/72$. A fixed coupling inside that interval is excluded. See the [derivation and limits of this test](crossover.md#a-test-on-actual-wilson-approximations).

## Module index

| File | Track | Key Definitions & Flagship Theorems |
| --- | --- | --- |
| [defs.lean](../../ym/lean/ym_mass_gap/defs.lean) | Core | `HasAdjointCasimir`, `su2_hasAdjointCasimir`, `su3`, `su3_hasAdjointCasimir`, `eps4`, `hodgeDual2`, `bpstConnection`, `SU2`, `chebyshevU`, `su2Char`, `su2Casimir`, `su2WeylIntegral`, `DiscreteOSSystem`, `ContinuousOSSystem`, `HasTransferGap`, `HasContinuousGap` |
| [statement_audit.lean](../../ym/lean/statement_audit.lean) | Audit | Independent validation of `su2`, `su3`, `SU2`, `hodgeDual2`, Bogomol'nyi splitting, and non-vacuity/sharpness of `HasTransferGap` & `DiscreteOSSystem` |
| [all_points_ym.lean](../../ym/lean/ym_mass_gap/classical_result/all_points_ym.lean) | Track A | `su3Witness_infinitesimallyIrreducible`, `su3_infinitesimallyIrreducible_dense`, `ym_su2_all_points_irreducible` (`_n3`, `_n4`), `ym_su2_all_points_gauss_gluing` (`_n3`, `_n4`) |
| [blowup.lean](../../ym/lean/ym_mass_gap/classical_result/blowup.lean) | Track A | `ymGram_det_eq_zero_of_reducible`, `ymGram_det_zero_at_vacuum`, `ym_linear_blowup_inv_d`, `ym_linear_cost_tendsto_top`, `ym_nonlinear_blowup_min_bound`, `ym_nonlinear_vacuum_barrier`, `ymRightInv_cost_upper_bound`, `ym_covariant_laplacian_coercivity`, `ym_faddeev_popov_pos` |
| [instantons.lean](../../ym/lean/ym_mass_gap/classical_result/instantons.lean) | Track A | `hodgeDual2_involution`, `bogomolnyi_pointwise`, `bogomolnyi_integrated`, `bpstConnection_contDiff`, `bpst_curvature`, `bpst_self_dual`, `bpst_yang_mills_eq`, `bpst_total_action_eq_eight_pi_sq`, `bpst_total_topo_eq_eight_pi_sq` |
| [asymptotic_freedom.lean](../../ym/lean/ym_mass_gap/classical_result/asymptotic_freedom.lean) | Track A | `ym_one_loop_beta0_eq`, `ym_one_loop_beta0_curvature`, `ym_beta0_su2`, `ym_beta0_su3`, `rgRunningCouplingSq_ode`, `asymptotic_freedom_tendsto_zero`, `lambdaYM_rg_invariant`, `rg_landau_pole_tendsto_top` |
| [osreconstruction.lean](../../ym/lean/ym_mass_gap/quantum/osreconstruction.lean) | Track B | `OSHilbert`, `osTransfer`, `OSContHilbert`, `osContSemigroup`, `os_discrete_mass_gap_iff_exp_decay`, `os_continuous_mass_gap_iff_exp_decay`, `os_discrete_limit_preserves_mass_gap`, `os_continuous_limit_preserves_mass_gap`, `os_scaling_limit_preserves_mass_gap`, `os_scaling_limit_transfer_gap_preserves_mass_gap` |
| [su2_harmonic.lean](../../ym/lean/ym_mass_gap/quantum/su2_harmonic.lean) | Track B | `su2_char_orthonormal`, `su2HeatKernel_weyl_integral_char`, `su2HeatKernel_spectral_gap`, `wilsonCharCoeff_pos`, `abs_wilsonCharCoeff_le`, `wilsonCharNormRatio_lt_one`, `wilsonCharCoeff_summable` |
| [ym2_d.lean](../../ym/lean/ym_mass_gap/quantum/ym2_d.lean) | Track B | `ym2DCylinderOS`, `ym2DForm_eq_weylIntegral`, `ym2d_su2_exact_mass_gap`, `ym2d_su2_mass_gap_sharp`, `ym2d_su2_excited_spectrum`, `ym2d_su2_wilson_area_law`, `ym2d_su2_fundamental_string_tension` |
| [wilson4_d.lean](../../ym/lean/ym_mass_gap/lattice/wilson4_d.lean) | Track B | `su2Haar`, `plaquetteHol4_gaugeTransform`, `wilsonAction4_gauge_invariant`, `wilsonLoop4_gauge_invariant`, `wilsonExpect4_gauge_invariant`, `wilson4D_polyakov_zero`, `wilson4D_site_reflection_positive`, `wilson4D_link_reflection_positive`, `dobrushin_cov_exp_decay`, `dobrushin_boundary_comparison`, `wilson4D_strong_coupling_decay`, `wilson4D_polyakov_confinement`, `wilson4D_infinite_volume_exists`, `hasTransferGap_of_connected_exp_decay_const`, `wilson4DInfiniteOS`, `wilson4D_strong_coupling_mass_gap` |
| [mass_gap_transfer.lean](../../ym/lean/ym_mass_gap/lattice/mass_gap_transfer.lean) | Track B | `holley_stroock_poincare`, `poincare_tensor_prod`, `poincare_product_glauber`, `hasTransferGap_iff_dirichlet`, `hasTransferGap_of_exp_decay_const`, `su2BesselI_strictAnti`, `su2WilsonRatio_strictAnti`, `su2WilsonRatio_asymptotic`, `wilsonHierarchicalOS_mass_gap`, `mk_su2_rg_flows_to_confinement`, `hierarchical_su2_continuum_mass_gap`, `UniformRGCrossover4D`, `ym4d_continuum_mass_gap_of_rg_crossover`, `ym4d_su2_continuum_mass_gap_of_rg_crossover`, `ym4d_su3_continuum_mass_gap_of_rg_crossover`, `ym4d_mass_gap_rg_invariant` |
| [`../lean/ym_mass_gap/lattice/excitation.lean`](../../ym/lean/ym_mass_gap/lattice/excitation.lean) | Extension | `wilson4D_genuine_excitation`, `wilson4D_plaq_multi_step_upper` |
| [`../lean/ym_mass_gap/lattice/survival.lean`](../../ym/lean/ym_mass_gap/lattice/survival.lean) | Extension | `Survival.Scaling`, `Survival.Survives`, `Survival.no_survival_below` |
| [ym_mass_gap.lean](../../ym/lean/ym_mass_gap.lean) | Entry | Public re-export of all 10 submodules |
| [audit.lean](../../ym/lean/audit.lean) | Audit | Type checks and `#print axioms` on all 83 flagship roots |

---

## Reproducing the checks

From `math/`, run `./verify.sh ym` for the main statements and exported roots. Use `./verify.sh crossover`, `./verify.sh survival` and `./verify.sh excitation` for the separate extensions.
