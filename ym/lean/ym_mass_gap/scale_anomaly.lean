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
public import ym_mass_gap.scale_anomaly.quantum_greenkubo_uv_theorems
public import ym_mass_gap.scale_anomaly.sphere_liouville_shield
public import ym_mass_gap.scale_anomaly.lr_commutation_bridge
public import ym_mass_gap.scale_anomaly.post_squaring_torus_bridge
public import ym_mass_gap.scale_anomaly.continuum_log2_wiring
public import ym_mass_gap.scale_anomaly.nonlocal_transport_rebalancing
public import ym_mass_gap.scale_anomaly.two_loop_greenkubo_bridge
public import ym_mass_gap.scale_anomaly.s3_weitzenbock_explicit
public import ym_mass_gap.scale_anomaly.s3_reflection_metric_lift
public import ym_mass_gap.scale_anomaly.kp_to_torus_purity_bridge
public import ym_mass_gap.scale_anomaly.dual_thomson_wsym_bridge
public import ym_mass_gap.scale_anomaly.submersion_dual_thomson
public import ym_mass_gap.scale_anomaly.brillouin_submersion_uv_collapse
public import ym_mass_gap.scale_anomaly.bare_wilson_uv_unconditional
public import ym_mass_gap.scale_anomaly.curved_hodge_dual_thomson
public import ym_mass_gap.scale_anomaly.top_bound_olympus_bridge
public import ym_mass_gap.scale_anomaly.rung1_rung2_bare_wilson_rg_step
public import ym_mass_gap.scale_anomaly.coupled_4d_step2_step3_bridge
public import ym_mass_gap.scale_anomaly.coarse_direction_flux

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
* `quantum_greenkubo_uv_theorems.lean`: Pivot 1A sub-AF exponential UV barrier recursion &
  continuum gap (`af_weighted_subexp_barrier_recursion`, `quantum_greenkubo_subexp_continuum_gap`,
  `su2_subexp_barrier_ceiling_gt_five` proving `5.38 < 6π²/11`), Dual Thomson variational
  Green–Kubo bound (`dual_thomson_hilbert_identity`, `dual_thomson_greenkubo_bound`) & Gate-1
  `U(1)` zero-mode control (`u1_zero_mode_greenkubo_le_four`, `u1_zero_mode_greenkubo_exact_four`),
  localized-block no-go (`localized_coarse_block_nogo`), eigenmode-weighted step
  (`eigenmode_weighted_twoscale_step`), and PR #31 unscaled Haar-RG `√β`-collapse no-go
  (`unscaled_haar_rg_sqrt_beta_collapse`).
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
* `continuum_log2_wiring.lean`: Zero-extra-assumption wiring of ANY `< log 2` torus threshold
  (`tori_log2_defect_decay`, `defect_and_pressure_of_log2_threshold`,
  `defect_and_pressure_of_log2_threshold_explicit`, `defect_and_pressure_of_any_lt_log2`) and the
  `100×` fixed-box `(4t)³ × t` 4-corner criterion (`defect_and_pressure_of_4corner_tenth`) into
  `RigidityStep.Test`, `ThermalBridge.pressure ≤ 1/2000`, `Torus.Rigid`, `Torus.Passes`,
  `Final.from_boxes`, and `Shift.Pass`.
* `nonlocal_transport_rebalancing.lean`: Skew-symmetric two-point curvature rebalancing
  (`skew_transport_net_zero`, `nonlocal_curvature_rebalancing`,
  `indefinite_curvature_rebalanced_positive`) and integral Doob ground-state spectral negativity
  (`nonlocal_doob_dirichlet_eq`, `nonlocal_doob_dirichlet_nonpos`) transferred from
  `results/plurality-is-stablest/`.
* `two_loop_greenkubo_bridge.lean`: Exact Helffer-Sjostrand kinetic variance drop and
  fluctuation screening (`helffer_sjostrand_kinetic_variance_drop`,
  `quantum_gk_kinetic_screening_bound`), universal 2-loop exponent `51/121`
  (`af_two_loop_exponent_eq_51_121`), exact discrete 2-loop step-count bound
  (`two_loop_af_step_count_bound`), and unified 2-loop + quantum Green-Kubo + summable
  non-Gaussian continuum mass-gap theorem (`af_weighted_summable_linear_recursion`,
  `quantum_gk_two_loop_master_continuum_gap`).
* `s3_weitzenbock_explicit.lean`: Exact non-perturbative `S^3` unit-quaternion plaquette
  coercivity (`s3_plaquette_norm_identity`, `s3_plaquette_exact_coercivity`), adjoint holonomy
  difference and sharp 4D Weitzenbock constant `C_W = 6 * (1 + sqrt 2)`
  (`s3_adjoint_holonomy_diff_exact`, `s3_plaquette_weitzenbock_commutator_sharp`,
  `su2_4d_weitzenbock_explicit_aperture`), and constructive closed-form `beta_UV` formulas
  (`peierls_beats_polynomial_explicit_beta_uv`, `peierls_beats_polynomial_log_beta_uv`).
* `s3_reflection_metric_lift.lean`: Exact symmetrized `S^3` staple-splitting identity
  (`s3_wilson_symmetrized_staple_identity`), chordal radial generator equivalence
  (`s3_chordal_radial_generator_eq`), and concave cubic metric lifting unconditional zero-gauge
  4D `SU(2)` reflection contraction past `1/8` to `2/15` and temporal past `3/20` to `4/25`
  (`s3_cubic_metric_beats_one_eighth`).
* `kp_to_torus_purity_bridge.lean`: Additive pointwise action-shift absorption and perturbed IR
  basin headroom certification (`kp_margin_additive_action_shift`,
  `perturbed_ir_basin_headroom_cert`), and end-to-end `KPMargin` to sharp `log 2` 4D `Tori`
  purity-bootstrap bridge with constructive box scale (`kp_margin_fires_tori_log2_bootstrap`,
  `kp_margin_explicit_box_scale`).
* `dual_thomson_wsym_bridge.lean`: Exact 1-link `S³` unit-quaternion Left+Right symmetric flux
  norm identity `‖(1/2)(X₁^L + X₁^R)‖² = 1 - (u₂² + u₃²)` (`s3_wsym_norm_sq_exact`,
  `s3_wsym_general_axis_exact`), zero-residual 1-link identity (`s3_one_link_wsym_zero_residual`),
  exact `S³` Gibbs integration `1 - 2 * su2CPerp κ ≤ 1 - 2/(2 + √(4 + κ²)) < 1` vs. Abelian
  `U(1)` identically `1` (`su2WSymGibbsEnergy_eq_one_sub_two_cPerp`,
  `s3_wsym_ricci_drop_vs_u1_gate1`), and exact 1-loop/2-loop Dual-Thomson perturbative hierarchy
  (`dual_thomson_order2_beats_four`, `dual_thomson_order2_hilbert_beats_four`,
  `dual_thomson_order1_competes_at_one_div_beta`).
* `submersion_dual_thomson.lean`: Universal finite-graph BCH submersion-Laplacian identity
  (`submersion_laplacian_universal_graph_identity`, `submersion_laplacian_horizontal_quadratic_form`,
  `submersion_laplacian_m_matrix_and_gate1`), 2nd-order Dual-Thomson strict `< 4` & AF continuum
  mass-gap wiring (`dual_thomson_second_order_strict_below_four`,
  `dual_thomson_second_order_to_af_continuum_gap`), and single-physical-box UV RG → bare-RP
  `< log 2` / 4-corner continuum bridge (`single_box_rg_to_4corner_continuum_gap`,
  `single_box_rg_to_log2_continuum_gap`, `single_box_rg_to_rigid`, `single_box_rg_to_shift_pass`,
  `single_box_rg_to_final_boxes`).
* `brillouin_submersion_uv_collapse.lean`: Continuous-Brillouin-zone residual-gauge Dirichlet ghost
  gap across ALL `k ∈ ℝ⁴` (`submersion_bloch_diamagnetic_lower`, `submersion_bloch_dirichlet_gap_all_k`),
  exact AM-GM concave sharp 2nd/3rd/order-`p` Dual-Thomson `β_UV` collapse and exact Neumann/gradient-flow
  telescoping (`dual_thomson_sharp_concave_beta_uv`, `dual_thomson_sharp_order3_beta_uv`,
  `dual_thomson_neumann_flow_telescoping`, `dual_thomson_sharp_orderP_beta_uv`,
  `dual_thomson_sharp_gate1_u1_obstruction`), continuum AF & 2-loop master mass-gap bridges
  (`dual_thomson_sharp_to_af_continuum_gap`, `dual_thomson_sharp_order3_to_af_continuum_gap`,
  `dual_thomson_sharp_to_two_loop_master_gap`, `dual_thomson_sharp_order3_to_two_loop_master_gap`,
  `dual_thomson_sharp_orderP_to_af_continuum_gap`, `dual_thomson_sharp_orderP_to_two_loop_master_gap`),
  generalized 2-loop UV-RG trapping cone & asymptotic scaling (`su2_uv_rg_general_trapping_cone_and_scaling`),
  and the certified `B = 385/100 = 3.85` `APE2(3/10)` collapse (`brillouin_submersion_certified_B385`,
  `brillouin_submersion_B385_continuum_gap`, `brillouin_submersion_uv_collapse_master`).
* `curved_hodge_dual_thomson.lean`: Exact curved-manifold Hodge-projected Dual-Thomson excess
  identity (`dual_thomson_hodge_excess_exact`), kernel-verified 4D `SU(2)` 1-loop AF margin
  (`curved_hodge_4d_su2_af_margin_cert`), Hodge-projected AF continuum mass-gap wiring
  (`dual_thomson_hodge_beats_af_continuum_gap`), exact 1-link `S^d` Ricci drop and 4-link gauge
  plaquette `4×` submersion amplification (`sphere_sd_exact_1loop_ricci_drop`,
  `gauge_plaquette_4link_exact_curved_s3_drop`), universal 7-color plaquette-disjoint cellular star
  partition on all of `ℤ⁴` (`cellular_star_mask_bounds`, `cellular_star_block_link_count`,
  `cellular_star_color7_plaquette_disjoint`), exact `S³` conformal Green's-function everywhere-positive
  Lyapunov–Weitzenböck shield vs. Gate-1 `U(1)` collapse (`antipodal_greens_hasDerivAt`,
  `antipodal_greens_laplacian_ratio_exact`, `s3_conformal_greens_everywhere_positive_vs_u1_gate1`),
  and exact `C`-parity swirl obstruction + `C`-even divergence-free bivector codifferential swirl
  (`odd_swirl_cannot_lower_sup_rayleigh`, `pureBivectorCodiff_lieDiv_zero_and_gate1`,
  `swirl_c_parity_dichotomy`).
* `bare_wilson_uv_unconditional.lean`: Unconditional bare 4D `SU(2)` Wilson soft-blocking
  disintegration & Law of Total Variance on literal `Config4 (2*L) (2*T)`
  (`coarseStraightMap4_continuous_and_gauge_covariant`,
  `bare_wilson4D_exact_soft_blocking_disintegration`), volume-uniform two-sided `Θ(log β)` bare-Wilson
  free-energy sandwich, expected plaquette defect `≤ 89/100`, & macroscopic dislocation suppression
  `≤ exp(-45/100 * 6V)` at `β = 385/100` (`integral_su2Haar_normTrace_eq`,
  `su2VMNorm_and_mean_eq_weyl`, `su2Z1_elementary_sandwich`,
  `wilson4D_expected_defect_le_free_energy_slope`, `wilson4D_peierls_bogoliubov_free_energy`,
  `wilson4D_twelve_color_jensen_free_energy_lower`, `wilson4D_unconditional_bounds_at_385`),
  unconditional continuous-Brillouin-zone horizontal fluctuation Hessian spectral gap
  `λ_min(H_hor(k)) ≥ 142/100` for ALL `k ∈ ℝ⁴` (`submersion_bloch_horizontal_hessian_gap_all_k`),
  direct literal 4D `APE2(3/10)` Weitzenböck half-floor `2 + (71/100) β` & torus submersion M-matrix
  dichotomy (`literal_4d_ape2_smallfield_weitzenbock_floor_unconditional`,
  `literal_4d_lattice_submersion_m_matrix_and_gate1`), and the two-region Peierls-tilted
  Dual-Thomson UV bridge & master theorem at `B = 385/100` (`two_region_dual_thomson_beats_af`,
  `two_region_peierls_tolerance_of_exp`, `bare_wilson_B385_weitzenbock_and_full_bz_cert`,
  `bare_wilson_B385_two_region_continuum_gap`, `bare_wilson_uv_385_unconditional_master`).
* `top_bound_olympus_bridge.lean`: Mount Olympus top-bound campaign directly on literal bare 4D
  `SU(2)` Wilson: periodic-torus link-hyperplane RP (`wilson4D_periodic_link_reflection_positive`,
  all `M ≥ 2, β ≥ 0`), finite-extremizer 1D & 4D arbitrary-polymer chessboard inequality
  (`abstract_periodic_chessboard_1d`, `wilson4D_polymer_chessboard_bound`), exact 2D Red-Black
  spin decimation + 2D pure-gauge peeling + 5-plane upper bound (`su2_2d_spin_redblack_decimation_upper`,
  `su2_2d_pure_gauge_upper`, `wilson4D_five_plane_redblack_upper`), unconditional `L`-uniform local
  per-plaquette & arbitrary-polymer Peierls dislocation bounds at `β ≥ 8, 10, 12, 15`
  (`wilson4D_local_polymer_peierls_bound`, `wilson4D_local_peierls_certified_8_10_12_15`), finite-torus
  7-color cellular-star disjointness & literal `wilsonAction4` zero-inter-star factorization
  (`torus_cellular_star_color7_plaquette_disjoint`, `wilson4D_color7_star_action_factorization`),
  volume-uniform dGTG `L = 7` overlap budget (`dgtg_color_overlap_budget`,
  `dgtg_7color_star_overlap_budget`, `olympus_7color_lyapunov_flexibility_separation`), dGTG
  local-to-global defect decoupling & unconditional `β ≥ 15` Peierls clearance of the certified
  `B_top ∈ {8, 10, 15}` Dual-Thomson margins (`dgtg_local_to_global_defect_decoupling`,
  `olympus_top_bound_certified_regimes_8_10_15`, `olympus_B15_unconditional_peierls_beats_margin`,
  `olympus_top_bound_two_region_continuum_gap`), finite-step RG bridge `15 → 8 → 3.85`
  (`olympus_finite_step_rg_bridge_15_to_8_to_385`), and master theorem (`top_bound_olympus_master`).
* `rung1_rung2_bare_wilson_rg_step.lean`: Unconditional Step 1 (Rung 1) & Step 2 (Rung 2) directly
  on literal bare 4D `SU(2)` Wilson (`SU2`, `su2Haar`, `Config4 (2*L) (2*T)`, `configHaar4`,
  `wilsonAction4`, `coarseStraightMap4`, `condWilsonExpect4`): exact Haar/Boltzmann IBP,
  `[X_a, X_b] = 2 ε_{abc} X_c` (`Ric(S³) = +2` vs. Gate-1 `U(1)` `Ric = 0`), literal
  Bochner–Bakry–Émery–Brascamp–Lieb (`config4_s3_bochner_bakry_emery_poincare_and_bl`),
  exact `S³` Haar Jacobian log-convexity `≥ 2/3` vs. `U(1) = 0`
  (`s3_haar_jacobian_strict_log_convex_vs_u1`), exact literal 2nd variations of 4D Wilson
  plaquettes & straight pinning (`wilson4D_plaquette_exact_second_variation`,
  `coarseStraightMap4_pin_exact_second_variation`), finite-torus 4D discrete Bloch Parseval
  (`torus4D_discrete_bloch_parseval_horizontal_gap`), unconditional small-field Bakry–Émery
  Hessian floor `2 + (71/100) β` (`wilson4D_literal_smallfield_bakry_emery_hessian_floor`),
  non-perturbative curved-manifold `S³` 2-term polynomial Dual-Thomson contraction beating 4D AF
  for ALL `κ ≥ 15` (and zero-cutoff `γ = 3` for `κ ≥ 140`) on literal `su2Haar` and 2-link
  `SU2 × SU2` (`su2_vmf_coarse_grad_eq_cov`, `su2_poly_dual_thomson_exact_div`,
  `su2_vmf_exact_moments_and_dual_thomson_cert`, `su2_2link_straight_block_dual_thomson_beats_af`),
  mandatory Gate-1 `U(1) ≅ S¹` lower bound `≥ 1 - 4/κ²` (`u1_s1_coarse_contraction_no_linear_drop`),
  literal 4D coarse-gradient covariance & Dual-Thomson inequality directly on `condWilsonExpect4`
  (`condWilsonExpect4_coarse_deriv_eq_cov`, `condWilson4D_literal_dual_thomson_bound`),
  4D submersion AF-beat (`rung2_4d_su2_submersion_beats_af_vs_u1`), and unified master theorem
  (`rung1_rung2_bare_wilson_master`).
* `coupled_4d_step2_step3_bridge.lean`: Coupled 4D Step 2 & Step 3 breakthroughs directly on
  literal bare 4D `SU(2)` Wilson (`Config4 (2*L) (2*T)`, `configHaar4`, `wilsonAction4`,
  `condWilsonExpect4`): explicit zero-Newton global `C^∞` cell-tree gauge coordinates
  `fixCellTree4` (15 tree / 49 free links per `2⁴` cell, `det ≡ 1`, strictly `G_res`-invariant,
  `cellTreeGauge4_fixes_tree_and_res_gauge_inv`), universal zero-Gribov-horizon diamagnetic floor
  `(43/100) ∑ ‖φ‖² ≤ covResGaugeEnergy4 U φ` on ALL of `Config4` with ZERO small-field cutoff
  (`torus4D_covariant_res_gauge_laplacian_no_gribov`), exact coupled-4D degree-3 Sylvester–Lyapunov
  flux cancellation `f₁ + f₂ + f₃ + (1/β) f₀` vs. Gate-1 `U(1)` collapse
  (`coupled_4d_degree3_sylvester_flux_cancellation`), centered-variance literal 4D Dual-Thomson
  (`condWilson4D_centered_dual_thomson_bound`), constructive finite-`β` AF-beat certification
  (`coupled_4d_step2_finite_beta_af_beat_cert`), globally `C¹` gauge-invariant volume-independent
  local Hermite plaquette cutoff (`smoothRamp01`, `localPlaqCutoff4_properties`), un-truncated
  3-term split-gap large-field Dual-Thomson directly on `condWilsonExpect4`
  (`condWilson4D_local_cutoff_large_field_dual_thomson`), constructive Peierls-barrier AF-beat
  (`step3_untruncated_local_cutoff_peierls_beats_af`), and unified master theorem
  (`coupled_4d_step2_step3_master`). Its flux constant `12` was measured on `L = 2` only.
  `coupled_4d_step2_step3_large_volume` uses `2`. The flux and gap bounds are hypotheses in both.
* `coarse_direction_flux.lean`: the flux inequality with all coarse links moving together
  (`cond_flux_bound`, `cond_full_gradient_bound`), a zero-defect version that needs no gap
  (`cond_flux_bound_exact`), smoothness of the straight-blocking action (`tot_smooth`), and one- and
  two-link bounds without a gap hypothesis (`one_link_no_gap`, `two_link_no_gap`, `two_link_u1`).
  It constructs no flux and proves no conditional gap on the coupled lattice.
-/
