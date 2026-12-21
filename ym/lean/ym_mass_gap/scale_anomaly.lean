module

public import ym_mass_gap.scale_anomaly.landau_shield
public import ym_mass_gap.scale_anomaly.haar_zero_defect
public import ym_mass_gap.scale_anomaly.corridor_endpoints
public import ym_mass_gap.scale_anomaly.strain_compensation
public import ym_mass_gap.scale_anomaly.dynamical_verdict
public import ym_mass_gap.scale_anomaly.gromov_strain_audit
public import ym_mass_gap.scale_anomaly.nonlocal_strain_revisit
public import ym_mass_gap.scale_anomaly.nonabelian_swirl_flow
public import ym_mass_gap.scale_anomaly.diffusive_iwf_bridge
public import ym_mass_gap.scale_anomaly.diffusive_curvature_screening
public import ym_mass_gap.scale_anomaly.deturck_soft_rg_bridge
public import ym_mass_gap.scale_anomaly.infinity_uv_bridge
public import ym_mass_gap.scale_anomaly.weitzenbock_deturck_bridge
public import ym_mass_gap.scale_anomaly.chordal_ricci_nonlinear_bridge
public import ym_mass_gap.scale_anomaly.quantum_greenkubo_bridge
public import ym_mass_gap.scale_anomaly.sphere_liouville_shield
public import ym_mass_gap.scale_anomaly.lr_commutation_bridge
public import ym_mass_gap.scale_anomaly.post_squaring_torus_bridge
public import ym_mass_gap.scale_anomaly.nonlocal_transport_rebalancing

/-!
# Scale-Anomaly Heat-Capacity Shield, Bulk-Variance Cancellation, and Intensive Strain Compensation

Root entry point for `ym_mass_gap.scale_anomaly`:

* `landau_shield.lean`: Universal all-real-coupling reflection nonnegativity (`reading_nonneg_all`),
  sharp one-sided Landau–Kolmogorov second-derivative interpolation (`landau_kolmogorov_one_sided`,
  `landau_kolmogorov_sharp_witness`, `landau_kolmogorov_optimal`), and the real-axis bulk-cancelled
  Scale-Anomaly Heat-Capacity Defect (`scaleHeatDefect A ν k b = 81 * Var_L(E) - Var_{3L}(E)`),
  which eliminates the `O(L⁴) = O(81ᵏ)` extensive specific heat that caused `VarianceShield`'s
  complex-disc slope bound to blow up as `O(L²) = O(9ᵏ)`.
* `haar_zero_defect.lean`: Exact 4D infinite-temperature volume laws (`energyMean_at_zero_exact_volume_law`,
  `energyVar_at_zero_exact_volume_law`) and unconditional proof that `scaleHeatDefect A ν k 0 = 0`
  identically across every triadic scale `k : ℕ`, every compact gauge group `G`, every probability
  measure `ν`, and every `Torus.Action G`.
* `corridor_endpoints.lean`: Formalizes `ScaleAnomalyShield` and `UniformScaleAnomalyShield`,
  proves all-coupling finite-box rigidity (`passes_of_log_sq_scaleHeatDefect`), the contrapositive
  soft-coupling falsification theorem (`soft_coupling_forces_scaleHeatDefect_blowup`), diverging
  calibrated couplings (`reached_of_log_sq_scaleHeatDefect`, `clay_adjoint_reached_of_scale_anomaly`,
  `su2Fund_reached_of_scale_anomaly`), the full all-group Clay endpoint (`clay_problem_of_scale_anomaly_shield`),
  and the triadic sub-scale physical Wilson seam bridge (`shift_pass_of_subscale_pressure`,
  `shift_pass_of_rg_scale_anomaly`) removing exact grid-divisibility between `3^(m+1)` and `L * D N`.
* `strain_compensation.lean`: Formalizes §§3, 8, and 9 of `ym/notes/compensation.md` in Lean:
  all-volume variational give-back & susceptibility bounds (`variational_giveback_upper`,
  `variational_slope_sqrt_susceptibility`, `surviving_fraction_of_susceptibility`), the exact
  Hilbert-space Dirichlet covariant strain cancellation (`strain_hessian_cancellation`,
  `strain_div_free_zero`, `intensive_strain_gap_survival`) bypassing extensive `χ_max ∝ L³`, and
  the Bochner heat-smoothing / connected Hessian–gradient balance split (`heat_gap_rate_identity`,
  `connected_vacuum_strain_negative`).
* `dynamical_verdict.lean`: Formalizes the proof-and-disproof verdict on `ScaleAnomalyShield` and
  `StrainFlow` for bare 4D compact simple Wilson gauge theories as `b → ∞`:
  (1) unconditional positive-coupling `ScaleAnomalyShield` on `[0, strongShieldRadius M]` (`> 0`)
      across all compact gauge groups (`scaleAnomalyShield_strong_coupling`,
      `su2Fund_scaleAnomalyShield_strong_coupling`);
  (2) post-crossover `WeakCouplingScaleAnomalyShield` anchored at any passing box `(k₀, β₀)`,
      bypassing intermediate bulk phase transitions (`passes_of_weak_coupling_scale_anomaly`,
      `length_bound_of_weak_coupling_corridor_shield`);
  (3) disproof of `[0, ∞)` `ScaleAnomalyShield` / `UniformScaleAnomalyShield` under Borgs–Kotecký
      first-order bulk phase coexistence with explicit `Θ(6561^(k+1))` corridor blowup
      (`bulk_coexistence_disproves_scaleAnomalyShield`,
      `two_phase_corridor_scaleHeatDefect_exponential_blowup`), disproof of local single-link
      intensive `StrainFlow` vs. global nonlocal trace permission on 4D `SU(N)`
      (`local_strainFlow_impossible_for_suN`, `global_trace_floor_permits_nonlocal_flow`), and
      the four-method no-go theorem (`existing_methods_four_obstructions`);
  (4) exact equivalence (`↔`) on `[0, B]` (`scaleAnomalyShield_iff_passes_interval`) and the
      5-way equivalence across all couplings `b ≥ 0` (`clay_sized_scaleAnomalyShield_five_way_iff`,
      `su2Fund_scaleAnomalyShield_five_way_iff`).
* `gromov_strain_audit.lean`: Audits proved and open Gromov conjectures for building a mode-averaged
  `StrainFlow` on 4D `SU(N)` Wilson gauge theory:
  (1) divergence-free Gromov eigenmode invariance & one-sided horizontal reduction
      (`gromov_div_free_eigenmode_invariance_and_reduction`), all-mode collapse
      (`gromov_all_mode_bound_iff_range_bound`), Pythagorean `L²` cost increase
      (`div_free_increases_l2_flow_cost`), and exact equivalence between approximate `L²`
      continuity repairs and the Poincaré spectral gap (`gromov_continuity_repair_iff_poincare_gap`);
  (2) explicit two-stage `Gromov.Physics` + Lüscher Casimir–Wilson strain split & Schwinger–Dyson
      identity (`two_stage_casimir_wilson_strain_split`);
  (3) intrinsic Cartan-rigidity dimension deficit `D < D(D+1)/2` (`intrinsic_strain_cartan_rigid_deficit`)
      and constant-mode formal-adjoint obstruction (`constant_kernel_blocks_local_right_inverse`);
  (4) gauge-equivariant horizontal trace concentration (`equivariant_horizontal_trace_floor`,
      `suN_horizontal_trace_enhancement`) and the `< 0.94%` 4D `SU(2)` razor margin
      `8 / 3 < suNAsympRate 2 < 8 / 3 + 3 / 100` (`su2_horizontal_floor_razor_margin`).
* `nonlocal_strain_revisit.lean`: Exact analytic revisit of nonlocal/mode-averaged coupling-flow
  strain (`compensation.md` §6, `scale-anomaly-shield.md` §2.6):
  (1) exact `SU(2)` quaternion Stage-2 Casimir & GTG commutator identities
      (`su2_im_sq_casimir_split`, `su2_im_dot_casimir_split`, `su2_commutator_eq_two_cross_sq`);
  (2) exact multi-eigenfunction Stage-2 Casimir–Wilson Lüscher inversion
      (`stage2_casimir_luscher_inversion`);
  (3) exact non-perturbative Integrated Wilson-Flow continuity, all-`T` Schwinger–Dyson identity,
      and Gaussian zero-residual theorem (`integrated_wilson_flow_continuity_and_sd`);
  (4) dynamic-exponent `z = 2` Langevin square-root transfer-gap recovery
      (`langevin_sqrt_mass_recovery`) and corrected `> 50%` 4D `SU(2)` horizontal trace-floor
      headroom (`su2_langevin_horizontal_headroom`).
* `nonabelian_swirl_flow.lean`: Exact non-Abelian divergence-free linkwise bracket swirls
  `w_f = [∇f, ∇P]_g` and antisymmetric bivector swirls (`swirlBracketField_abelian_zero`,
  `swirlBracketField_haar_div_zero`, `swirlBracketField_lieDiv_zero`,
  `swirlBracketField_preserves_continuity_and_strain`, `bivectorSwirl_lieDiv_zero`).
* `diffusive_iwf_bridge.lean`: Diffusive Langevin semigroup bridge `u_diff = ∫₀ᵀ e^{-t L_β} P_c dt`,
  eliminating the deterministic IWF pullback-Laplacian explosion defect identically
  (`diffusive_iwf_continuity_and_strain`, `diffusive_vs_deterministic_iwf_defect`,
  `heat_kernel_gap_free_smoothing_bound`).
* `diffusive_curvature_screening.lean`: End-to-end diffusive screening-time → continuum OS mass gap
  bridge (`diffusive_screening_time_yields_continuum_gap`), volume-uniform gapped vs. massless
  `O(1/L²)` screening-time dichotomy (`diffusive_screening_time_dichotomy`), non-convex late-time
  Polchinski curvature screening bound (`nonconvex_polchinski_diffusive_screening_time`), exact
  two-scale conditional Langevin–Poincaré recursion (`two_scale_conditional_poincare_step`,
  `multiscale_poincare_inv_gap_recursion`), and exact 4D asymptotic-freedom mass-gap recovery
  (`multiscale_langevin_af_scaling_exact`, `multiscale_langevin_to_continuum_gap`).
* `deturck_soft_rg_bridge.lean`: Zero-trig Levi-Civita parallel-transport isometry, Cartan–Schouten
  vs. Levi-Civita spherical index contraction, 4D O'Neill transverse-polarization variance theorem,
  exact straight-blocking `θ = 1/2` & general Jacobian `1/λ_min` Dirichlet bounds, soft block-spin
  two-scale Poincaré step, and hybrid `DeTrkLC`-basin continuum bridge.
* `infinity_uv_bridge.lean`: Exact infinite-volume 4D `n`-step APE hard-blocking formula
  (`ape_4d_hard_blocking_exact_formula`, proving `APE2(0.30)` has `θ_hard = 625/162 < 4` all the way
  to `β = ∞`), exact universal soft-pinning constant `θ_soft = 4` across all kernels and `λ > 0`
  (`soft_block_spin_k0_variational_theta_four`), soft-convolution IR preservation & high-`λ` UV
  precision control (`soft_convolution_ir_preservation_and_uv_distortion`), small-field conditional
  Hessian linear growth (`small_field_conditional_hessian_linear_growth`), Peierls suppression vs.
  polynomial island gap & `U(1)` exponential barrier dichotomy (`peierls_beats_polynomial_island_gap`,
  `exponential_barrier_defeats_peierls`), and the master three-regime `[0, β_low] + [β_low, β_UV] +
  [β_UV, ∞)` all-`β → ∞` continuum mass gap theorem (`three_regime_all_beta_to_infinity_continuum_gap`).
* `weitzenbock_deturck_bridge.lean`: Exact 4D `ℤ⁴` Hodge–DeTurck cancellation of all 12
  perpendicular plaquette links (`hodge_deturck_cancels_all_twelve_perpendicular_links`),
  universal non-Abelian covariant Laplacian `L¹`-non-expansiveness across all compact groups
  and all `β ≥ 0` (`covariant_laplacian_l1_nonexpansive`), bare Wilson `β < 1/12` vs.
  Weitzenböck–DeTurck all-`β` small-field contraction
  (`bare_wilson_vs_weitzenbock_deturck_contraction`), the multiscale polynomial-UV-gap miracle
  showing even `1/β` worst-case island decay recovers an exact continuum OS mass gap with zero
  exponent loss (`multiscale_linear_inv_gap_recursion`,
  `multiscale_linear_inv_gap_to_continuum_gap`), and Swendsen–Creutz middle-window step bounds
  (`mcrg_matched_middle_window_step_bound`).
* `chordal_ricci_nonlinear_bridge.lean`: Exact `S³` chordal reflection eigenfunction
  (`s3_chordal_reflection_eigenfunction_exact`, proving `4 ρ'' - 4 tan(r/2) ρ' = -3 ρ` with
  50% lift past `β < 1/12` to `1/8` and 3× non-Abelian advantage over `U(1)`), non-Abelian
  Ricci + commutator drop strictly below `θ_soft = 4` (`su2_ricci_pushes_theta_strictly_below_four`),
  exact non-Gaussian change-of-variables coarse-Dirichlet bound (`nonlinear_soft_block_coarse_grad_bound`),
  and summable non-Gaussian `θ_j ≤ 4 (1 + d_j)` continuum mass gap
  (`multiscale_summable_theta_error_recursion`, `multiscale_summable_theta_error_to_continuum_gap`).
* `quantum_greenkubo_bridge.lean`: Exact all-orders Hilbert-space quantum Green–Kubo
  coarse-Dirichlet bound (`quantum_greenkubo_coarse_dirichlet_exact`, sharp equality at the
  exact Poisson solution without classical `H_BE^{-2}` approximation!), exact asymptotic-freedom
  coupling-ratio shrinkage `4 * (β_coarse / β_fine) < 4` (`af_coupling_rescaling_theta_strictly_below_four`),
  and the exact `β_0`-matched coupling-weighted physical-metric continuum mass gap theorem
  (`af_weighted_poincare_recursion`, `quantum_greenkubo_af_weighted_continuum_gap`) canceling
  every factor of `β` identically into `√(1 / (β_0 * C_0)) ≤ m_0`!
* `sphere_liouville_shield.lean`: Compact-sphere (`S^d` / `SU(2) ≅ S^3`) hyperbolic-foliation
  Liouville positivity shield (`sphere_liouville_shield_iff`, `conformal_cancellation_at_quarter`,
  `su2_witten_vs_u1_gate1_contrast`, `sphere_liouville_pointwise_identity`) transferred from
  `results/lieb-thirring-radial-sharp/`.
* `lr_commutation_bridge.lean`: Curvature-free twisted left–right carré du champ contraction
  (`twisted_lr_carre_du_champ_contraction`), exact charge-conjugation even/odd parity cancellation
  (`charge_conj_mixed_term_zero`, `charge_conj_pythagorean_split`, `charge_conj_dirichlet_swap`),
  and Abelian `U(1)` Gate-1 vanishing (`abelian_lr_defect_vanishes`) transferred from
  `results/vertex-transitive-expander-cutoff/`.
* `post_squaring_torus_bridge.lean`: Exact sharp `Ψ < log 2` ceiling for 4D Yang–Mills purity
  bootstrapping (`tori_universal_log2_threshold`, `tori_threshold_arbitrarily_close_to_log2`),
  2-fold degenerate gapless counterexample at `Ψ = log 2` (`tori_log2_sharpness`), and universal
  4D Casimir shift positivity (`tori_casimir_energy_superadditivity`) transferred and sharpened
  from `results/haldane-spin-2-chain/`.
* `nonlocal_transport_rebalancing.lean`: Skew-symmetric two-point curvature rebalancing
  (`skew_transport_net_zero`, `nonlocal_curvature_rebalancing`,
  `indefinite_curvature_rebalanced_positive`) and integral Doob ground-state spectral negativity
  (`nonlocal_doob_dirichlet_eq`, `nonlocal_doob_dirichlet_nonpos`) transferred from
  `results/plurality-is-stablest/`.
-/
