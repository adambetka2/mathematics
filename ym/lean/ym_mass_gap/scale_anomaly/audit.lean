import ym_mass_gap.scale_anomaly

-- Module 1: Scale-Anomaly Heat-Capacity Shield & Reflection-Positivity Landau–Kolmogorov Bound
#print axioms YMMassGap.ScaleAnomaly.landau_kolmogorov_one_sided
#print axioms YMMassGap.ScaleAnomaly.landau_kolmogorov_sharp_witness
#print axioms YMMassGap.ScaleAnomaly.landau_kolmogorov_optimal
#print axioms YMMassGap.ScaleAnomaly.landau_kolmogorov_concave
#print axioms YMMassGap.ScaleAnomaly.scaleHeatDefect_cancels_bulk
#print axioms YMMassGap.ScaleAnomaly.groupResponse_eq_energyMean_diff
#print axioms YMMassGap.ScaleAnomaly.hasDerivAt_groupResponse
#print axioms YMMassGap.ScaleAnomaly.reading_nonneg_all
#print axioms YMMassGap.ScaleAnomaly.reading_slope_of_scaleHeatDefect
#print axioms YMMassGap.ScaleAnomaly.corridor_slope_of_scaleHeatDefect
#print axioms YMMassGap.ScaleAnomaly.slope_of_nonpos_scaleHeatDefect

-- Module 2: Exact 4D Infinite-Temperature Bulk Heat-Capacity Cancellation
#print axioms YMMassGap.ScaleAnomaly.links_integral_equiv
#print axioms YMMassGap.ScaleAnomaly.links_integral_comp_emb
#print axioms YMMassGap.ScaleAnomaly.links_integral_mul_disjoint
#print axioms YMMassGap.ScaleAnomaly.energyMean_at_zero_exact_volume_law
#print axioms YMMassGap.ScaleAnomaly.energyVar_at_zero_exact_volume_law
#print axioms YMMassGap.ScaleAnomaly.scaleHeatDefect_at_zero_eq_zero

-- Module 3: Corridor, All-Group Clay Endpoints, Falsification, & Shifted-Seam Bridge
#print axioms YMMassGap.ScaleAnomaly.scaleAnomalyShield_zero_coupling
#print axioms YMMassGap.ScaleAnomaly.corridor_of_scale_anomaly_shield
#print axioms YMMassGap.ScaleAnomaly.passes_of_scale_anomaly_shield
#print axioms YMMassGap.ScaleAnomaly.passes_of_log_sq_scaleHeatDefect
#print axioms YMMassGap.ScaleAnomaly.soft_coupling_forces_scaleHeatDefect_blowup
#print axioms YMMassGap.ScaleAnomaly.length_bound_of_uniform_scaleHeatDefect
#print axioms YMMassGap.ScaleAnomaly.reached_of_log_sq_scaleHeatDefect
#print axioms YMMassGap.ScaleAnomaly.clay_adjoint_reached_of_scale_anomaly
#print axioms YMMassGap.ScaleAnomaly.su2Fund_reached_of_scale_anomaly
#print axioms YMMassGap.ScaleAnomaly.clay_problem_of_scale_anomaly_shield
#print axioms YMMassGap.ScaleAnomaly.reading_le_of_le_rung
#print axioms YMMassGap.ScaleAnomaly.two_thousand_le_rung_of_six_le
#print axioms YMMassGap.ScaleAnomaly.shift_pass_of_subscale_pressure
#print axioms YMMassGap.ScaleAnomaly.shift_pass_of_rg_scale_anomaly

-- Module 4: Coupling-Flow Strain Identity, Variational Susceptibility, & Heat-Flow Balance
#print axioms YMMassGap.ScaleAnomaly.variational_giveback_upper
#print axioms YMMassGap.ScaleAnomaly.variational_giveback_lower
#print axioms YMMassGap.ScaleAnomaly.variational_slope_sqrt_susceptibility
#print axioms YMMassGap.ScaleAnomaly.surviving_fraction_of_susceptibility
#print axioms YMMassGap.ScaleAnomaly.strain_hessian_cancellation
#print axioms YMMassGap.ScaleAnomaly.strain_div_free_zero
#print axioms YMMassGap.ScaleAnomaly.dirichlet_grad_norm_sq
#print axioms YMMassGap.ScaleAnomaly.intensive_strain_gap_survival
#print axioms YMMassGap.ScaleAnomaly.heat_gap_rate_identity
#print axioms YMMassGap.ScaleAnomaly.connected_vacuum_strain_negative

-- Module 5: Formal Dynamical Verdict (Positive Strong/Post-Crossover Proofs, Disproofs, & 5-Way Equivalence)
#print axioms YMMassGap.ScaleAnomaly.ScaleAnomalyShield.mono
#print axioms YMMassGap.ScaleAnomaly.reading_le_two_thousandth_strong_coupling
#print axioms YMMassGap.ScaleAnomaly.scaleAnomalyShield_strong_coupling
#print axioms YMMassGap.ScaleAnomaly.su2Fund_bound_two
#print axioms YMMassGap.ScaleAnomaly.su2Fund_scaleAnomalyShield_strong_coupling
#print axioms YMMassGap.ScaleAnomaly.shifted_corridor_of_weak_scale_anomaly
#print axioms YMMassGap.ScaleAnomaly.passes_of_weak_coupling_scale_anomaly
#print axioms YMMassGap.ScaleAnomaly.length_bound_of_weak_coupling_corridor_shield
#print axioms YMMassGap.ScaleAnomaly.bulk_coexistence_disproves_scaleAnomalyShield
#print axioms YMMassGap.ScaleAnomaly.two_phase_corridor_scaleHeatDefect_exponential_blowup
#print axioms YMMassGap.ScaleAnomaly.sixStaple_dobrushin_obstruction
#print axioms YMMassGap.ScaleAnomaly.local_strainFlow_impossible_for_suN
#print axioms YMMassGap.ScaleAnomaly.global_trace_floor_permits_nonlocal_flow
#print axioms YMMassGap.ScaleAnomaly.existing_methods_four_obstructions
#print axioms YMMassGap.ScaleAnomaly.scaleAnomalyShield_iff_passes_interval
#print axioms YMMassGap.ScaleAnomaly.uniform_corridor_shield_calibration_linear_growth
#print axioms YMMassGap.ScaleAnomaly.clay_sized_scaleAnomalyShield_five_way_iff
#print axioms YMMassGap.ScaleAnomaly.su2Fund_scaleAnomalyShield_five_way_iff

-- Module 6: Audit of Proved & Open Gromov Conjectures for Mode-Averaged StrainFlow
#print axioms YMMassGap.ScaleAnomaly.gromov_div_free_eigenmode_invariance_and_reduction
#print axioms YMMassGap.ScaleAnomaly.gromov_all_mode_bound_iff_range_bound
#print axioms YMMassGap.ScaleAnomaly.div_free_increases_l2_flow_cost
#print axioms YMMassGap.ScaleAnomaly.gromov_continuity_repair_iff_poincare_gap
#print axioms YMMassGap.ScaleAnomaly.two_stage_casimir_wilson_strain_split
#print axioms YMMassGap.ScaleAnomaly.intrinsic_strain_cartan_rigid_deficit
#print axioms YMMassGap.ScaleAnomaly.constant_kernel_blocks_local_right_inverse
#print axioms YMMassGap.ScaleAnomaly.equivariant_horizontal_trace_floor
#print axioms YMMassGap.ScaleAnomaly.suN_horizontal_trace_enhancement
#print axioms YMMassGap.ScaleAnomaly.su2_horizontal_floor_razor_margin

-- Module 7: Nonlocal & Stage-2 Coupling-Flow Strain Revisit
#print axioms YMMassGap.ScaleAnomaly.su2_im_sq_casimir_split
#print axioms YMMassGap.ScaleAnomaly.su2_im_dot_casimir_split
#print axioms YMMassGap.ScaleAnomaly.su2_commutator_eq_two_cross_sq
#print axioms YMMassGap.ScaleAnomaly.stage2_casimir_luscher_inversion
#print axioms YMMassGap.ScaleAnomaly.integrated_wilson_flow_continuity_and_sd
#print axioms YMMassGap.ScaleAnomaly.langevin_sqrt_mass_recovery
#print axioms YMMassGap.ScaleAnomaly.su2_langevin_horizontal_headroom

-- Module 8: Exact Non-Abelian Divergence-Free Swirling Flows
#print axioms YMMassGap.ScaleAnomaly.swirlBracketField_abelian_zero
#print axioms YMMassGap.ScaleAnomaly.swirlBracketField_orth_right
#print axioms YMMassGap.ScaleAnomaly.swirlBracketField_orth_left
#print axioms YMMassGap.ScaleAnomaly.swirlBracketField_haar_div_zero
#print axioms YMMassGap.ScaleAnomaly.swirlBracketField_lieDiv_zero
#print axioms YMMassGap.ScaleAnomaly.swirlBracketField_preserves_continuity_and_strain
#print axioms YMMassGap.ScaleAnomaly.bivectorSwirl_lieDiv_zero

-- Module 9: Diffusive Langevin-Flow Continuity Bridge
#print axioms YMMassGap.ScaleAnomaly.diffusive_iwf_continuity_and_strain
#print axioms YMMassGap.ScaleAnomaly.diffusive_vs_deterministic_iwf_defect
#print axioms YMMassGap.ScaleAnomaly.heat_kernel_gap_free_smoothing_bound

-- Module 10: Diffusive Curvature Screening & Exact Multiscale Langevin-Poincaré Recursion
#print axioms YMMassGap.ScaleAnomaly.diffusive_screening_time_yields_continuum_gap
#print axioms YMMassGap.ScaleAnomaly.diffusive_screening_time_dichotomy
#print axioms YMMassGap.ScaleAnomaly.nonconvex_polchinski_diffusive_screening_time
#print axioms YMMassGap.ScaleAnomaly.two_scale_conditional_poincare_step
#print axioms YMMassGap.ScaleAnomaly.multiscale_poincare_inv_gap_recursion
#print axioms YMMassGap.ScaleAnomaly.multiscale_langevin_af_scaling_exact
#print axioms YMMassGap.ScaleAnomaly.multiscale_langevin_to_continuum_gap
#print axioms YMMassGap.ScaleAnomaly.kendall_cranston_sphere_curvature_drift
#print axioms YMMassGap.ScaleAnomaly.eberle_concave_metric_contraction
#print axioms YMMassGap.ScaleAnomaly.oneill_submersion_ricci_boost

-- Module 11: Zero-Trig Levi-Civita Isometry, 4D O'Neill Variance, Blocking Jacobian, & Soft-RG Bridge
#print axioms YMMassGap.ScaleAnomaly.cartan_schouten_zero_vs_levi_civita_sphere_index
#print axioms YMMassGap.ScaleAnomaly.zero_trig_levi_civita_pt_isometry
#print axioms YMMassGap.ScaleAnomaly.oneill_4d_transverse_variance_theorem
#print axioms YMMassGap.ScaleAnomaly.straight_two_link_blocking_dirichlet_exact
#print axioms YMMassGap.ScaleAnomaly.general_blocking_jacobian_dirichlet_bound
#print axioms YMMassGap.ScaleAnomaly.soft_block_spin_two_scale_poincare_step
#print axioms YMMassGap.ScaleAnomaly.deturck_basin_multiscale_continuum_gap
#print axioms YMMassGap.ScaleAnomaly.deturck_basin_shrinks_middle_window

-- Module 12: Exact Infinite-Volume 4D UV Spectrum, Peierls Island Dichotomy, & Three-Regime beta -> inf Bridge
#print axioms YMMassGap.ScaleAnomaly.ape_4d_hard_blocking_exact_formula
#print axioms YMMassGap.ScaleAnomaly.soft_block_spin_k0_variational_theta_four
#print axioms YMMassGap.ScaleAnomaly.soft_convolution_ir_preservation_and_uv_distortion
#print axioms YMMassGap.ScaleAnomaly.small_field_conditional_hessian_linear_growth
#print axioms YMMassGap.ScaleAnomaly.peierls_beats_polynomial_island_gap
#print axioms YMMassGap.ScaleAnomaly.exponential_barrier_defeats_peierls
#print axioms YMMassGap.ScaleAnomaly.uv_linear_gap_recursion_improvement
#print axioms YMMassGap.ScaleAnomaly.three_regime_all_beta_to_infinity_continuum_gap

-- Module 13: Exact 4D Lattice Hodge-DeTurck Cancellation, Covariant L1 Non-Expansiveness, & Polynomial-UV-Gap Miracle
#print axioms YMMassGap.ScaleAnomaly.hodge_deturck_cancels_all_twelve_perpendicular_links
#print axioms YMMassGap.ScaleAnomaly.covariant_laplacian_l1_nonexpansive
#print axioms YMMassGap.ScaleAnomaly.bare_wilson_vs_weitzenbock_deturck_contraction
#print axioms YMMassGap.ScaleAnomaly.multiscale_linear_inv_gap_recursion
#print axioms YMMassGap.ScaleAnomaly.multiscale_linear_inv_gap_to_continuum_gap
#print axioms YMMassGap.ScaleAnomaly.mcrg_matched_middle_window_step_bound

-- Module 14: Exact S^3 Chordal Reflection Eigenfunction, Non-Abelian Ricci Drop < 4, & Non-Gaussian Theta Bridge
#print axioms YMMassGap.ScaleAnomaly.s3_chordal_reflection_eigenfunction_exact
#print axioms YMMassGap.ScaleAnomaly.su2_ricci_pushes_theta_strictly_below_four
#print axioms YMMassGap.ScaleAnomaly.nonlinear_soft_block_coarse_grad_bound
#print axioms YMMassGap.ScaleAnomaly.multiscale_summable_theta_error_recursion
#print axioms YMMassGap.ScaleAnomaly.multiscale_summable_theta_error_to_continuum_gap

-- Module 15: Exact Quantum Green-Kubo Coarse-Dirichlet Bound & Beta_0-Matched AF Telescoping Bridge
#print axioms YMMassGap.ScaleAnomaly.quantum_greenkubo_coarse_dirichlet_exact
#print axioms YMMassGap.ScaleAnomaly.af_coupling_rescaling_theta_strictly_below_four
#print axioms YMMassGap.ScaleAnomaly.af_weighted_poincare_recursion
#print axioms YMMassGap.ScaleAnomaly.quantum_greenkubo_af_weighted_continuum_gap

-- Module 16: UV Quantum Green-Kubo Upgrades (Pivot 1A, Dual Thomson, Gate-1 U(1), No-Go 1.1/1.2 & PR #31 Scaling Collapse)
#print axioms YMMassGap.ScaleAnomaly.af_weighted_subexp_barrier_recursion
#print axioms YMMassGap.ScaleAnomaly.quantum_greenkubo_subexp_continuum_gap
#print axioms YMMassGap.ScaleAnomaly.su2_subexp_barrier_ceiling_gt_five
#print axioms YMMassGap.ScaleAnomaly.dual_thomson_hilbert_identity
#print axioms YMMassGap.ScaleAnomaly.dual_thomson_greenkubo_bound
#print axioms YMMassGap.ScaleAnomaly.u1_zero_mode_greenkubo_le_four
#print axioms YMMassGap.ScaleAnomaly.u1_zero_mode_greenkubo_exact_four
#print axioms YMMassGap.ScaleAnomaly.localized_coarse_block_nogo
#print axioms YMMassGap.ScaleAnomaly.eigenmode_weighted_twoscale_step
#print axioms YMMassGap.ScaleAnomaly.unscaled_haar_rg_sqrt_beta_collapse

-- Module 17: Zero-Axiom 100x-693x log 2 & 4-Corner Torus Continuum Wiring
#print axioms YMMassGap.ScaleAnomaly.ContinuumLog2Wiring.tori_log2_defect_decay
#print axioms YMMassGap.ScaleAnomaly.ContinuumLog2Wiring.defect_and_pressure_of_log2_threshold
#print axioms YMMassGap.ScaleAnomaly.ContinuumLog2Wiring.defect_and_pressure_of_log2_threshold_explicit
#print axioms YMMassGap.ScaleAnomaly.ContinuumLog2Wiring.defect_and_pressure_of_any_lt_log2
#print axioms YMMassGap.ScaleAnomaly.ContinuumLog2Wiring.tori_4corner_window_42
#print axioms YMMassGap.ScaleAnomaly.ContinuumLog2Wiring.defect_and_pressure_of_4corner_tenth
#print axioms YMMassGap.ScaleAnomaly.ContinuumLog2Wiring.rigid_of_log2_threshold
#print axioms YMMassGap.ScaleAnomaly.ContinuumLog2Wiring.passes_of_log2_threshold
#print axioms YMMassGap.ScaleAnomaly.ContinuumLog2Wiring.rigid_of_4corner_tenth
#print axioms YMMassGap.ScaleAnomaly.ContinuumLog2Wiring.passes_of_4corner_tenth
#print axioms YMMassGap.ScaleAnomaly.ContinuumLog2Wiring.shift_pass_of_log2_threshold
#print axioms YMMassGap.ScaleAnomaly.ContinuumLog2Wiring.shift_pass_of_4corner_tenth
#print axioms YMMassGap.ScaleAnomaly.ContinuumLog2Wiring.final_from_log2_boxes
#print axioms YMMassGap.ScaleAnomaly.ContinuumLog2Wiring.final_from_4corner_boxes
#print axioms YMMassGap.ScaleAnomaly.ContinuumLog2Wiring.defect_and_pressure_of_pressure_eight_135

-- Module 18: Helffer-Sjostrand Quantum Green-Kubo Screening & 2-Loop AF Continuum Bridge
#print axioms YMMassGap.ScaleAnomaly.helffer_sjostrand_kinetic_variance_drop
#print axioms YMMassGap.ScaleAnomaly.quantum_gk_kinetic_screening_bound
#print axioms YMMassGap.ScaleAnomaly.af_two_loop_exponent_eq_51_121
#print axioms YMMassGap.ScaleAnomaly.two_loop_af_step_count_bound
#print axioms YMMassGap.ScaleAnomaly.af_weighted_summable_linear_recursion
#print axioms YMMassGap.ScaleAnomaly.quantum_gk_two_loop_master_continuum_gap

-- Module 19: Non-Perturbative S^3 Coercivity, Explicit 4D Weitzenbock C_W, & Constructive beta_UV
#print axioms YMMassGap.ScaleAnomaly.quatNormSq_mul
#print axioms YMMassGap.ScaleAnomaly.s3_plaquette_norm_identity
#print axioms YMMassGap.ScaleAnomaly.s3_plaquette_exact_coercivity
#print axioms YMMassGap.ScaleAnomaly.s3_adjoint_holonomy_diff_exact
#print axioms YMMassGap.ScaleAnomaly.s3_plaquette_weitzenbock_commutator_sharp
#print axioms YMMassGap.ScaleAnomaly.su2_4d_weitzenbock_explicit_aperture
#print axioms YMMassGap.ScaleAnomaly.peierls_beats_polynomial_explicit_beta_uv
#print axioms YMMassGap.ScaleAnomaly.peierls_beats_polynomial_log_beta_uv

-- Module 20: Symmetrized S^3 Staple Identity & Concave Cubic Reflection Lift Past beta = 1/8
#print axioms YMMassGap.ScaleAnomaly.s3_wilson_symmetrized_staple_identity
#print axioms YMMassGap.ScaleAnomaly.s3_chordal_radial_generator_eq
#print axioms YMMassGap.ScaleAnomaly.s3_cubic_metric_beats_one_eighth

-- Module 21: Perturbed IR Basin Action-Shift Absorption & KPMargin to Sharp log 2 Tori Bridge
#print axioms YMMassGap.ScaleAnomaly.kp_margin_additive_action_shift
#print axioms YMMassGap.ScaleAnomaly.perturbed_ir_basin_headroom_cert
#print axioms YMMassGap.ScaleAnomaly.kp_margin_fires_tori_log2_bootstrap
#print axioms YMMassGap.ScaleAnomaly.kp_margin_explicit_box_scale

-- Module 22: Exact 1-Link S^3 Left+Right Symmetric Dual-Thomson Ricci Drop & 1-Loop/2-Loop Hierarchy
#print axioms YMMassGap.ScaleAnomaly.su2X1R_eq_qmul_adjoint
#print axioms YMMassGap.ScaleAnomaly.s3_wsym_norm_sq_exact
#print axioms YMMassGap.ScaleAnomaly.s3_wsym_general_axis_exact
#print axioms YMMassGap.ScaleAnomaly.s3_one_link_wsym_zero_residual
#print axioms YMMassGap.ScaleAnomaly.su2WSymGibbsEnergy_eq_one_sub_two_cPerp
#print axioms YMMassGap.ScaleAnomaly.s3_wsym_ricci_drop_vs_u1_gate1
#print axioms YMMassGap.ScaleAnomaly.dual_thomson_order2_beats_four
#print axioms YMMassGap.ScaleAnomaly.dual_thomson_order2_hilbert_beats_four
#print axioms YMMassGap.ScaleAnomaly.dual_thomson_order1_competes_at_one_div_beta

-- Module 23: Universal Finite-Graph Submersion Laplacian Identity, 2nd-Order Dual-Thomson AF Bridge, & Single-Box RG → Bare-RP Bridge
#print axioms YMMassGap.ScaleAnomaly.submersion_laplacian_universal_graph_identity
#print axioms YMMassGap.ScaleAnomaly.submersion_laplacian_horizontal_quadratic_form
#print axioms YMMassGap.ScaleAnomaly.submersion_laplacian_m_matrix_and_gate1
#print axioms YMMassGap.ScaleAnomaly.dual_thomson_second_order_strict_below_four
#print axioms YMMassGap.ScaleAnomaly.dual_thomson_second_order_to_af_continuum_gap
#print axioms YMMassGap.ScaleAnomaly.single_box_rg_to_4corner_continuum_gap
#print axioms YMMassGap.ScaleAnomaly.single_box_rg_to_log2_continuum_gap
#print axioms YMMassGap.ScaleAnomaly.single_box_rg_to_rigid
#print axioms YMMassGap.ScaleAnomaly.single_box_rg_to_shift_pass
#print axioms YMMassGap.ScaleAnomaly.single_box_rg_to_final_boxes

-- Module 24: Curved-Manifold Hodge-Projected Dual-Thomson, 7-Color Cellular Star Z^4 Partition,
-- Exact S^3 Conformal Green's-Function Shield, & C-Even Bivector Codifferential Swirl
#print axioms YMMassGap.ScaleAnomaly.dual_thomson_hodge_excess_exact
#print axioms YMMassGap.ScaleAnomaly.curved_hodge_4d_su2_af_margin_cert
#print axioms YMMassGap.ScaleAnomaly.dual_thomson_hodge_beats_af_continuum_gap
#print axioms YMMassGap.ScaleAnomaly.sphere_sd_exact_1loop_ricci_drop
#print axioms YMMassGap.ScaleAnomaly.gauge_plaquette_4link_exact_curved_s3_drop
#print axioms YMMassGap.ScaleAnomaly.cellular_star_mask_bounds
#print axioms YMMassGap.ScaleAnomaly.cellular_star_block_link_count
#print axioms YMMassGap.ScaleAnomaly.cellular_star_color7_plaquette_disjoint
#print axioms YMMassGap.ScaleAnomaly.antipodal_greens_hasDerivAt
#print axioms YMMassGap.ScaleAnomaly.antipodal_greens_laplacian_ratio_exact
#print axioms YMMassGap.ScaleAnomaly.s3_conformal_greens_everywhere_positive_vs_u1_gate1
#print axioms YMMassGap.ScaleAnomaly.odd_swirl_cannot_lower_sup_rayleigh
#print axioms YMMassGap.ScaleAnomaly.pureBivectorCodiff_lieDiv_zero_and_gate1
#print axioms YMMassGap.ScaleAnomaly.swirl_c_parity_dichotomy

-- Module 25: Bulk-Brillouin-Zone O'Neill Submersion & Sharp 2nd/3rd-Order Dual-Thomson UV Collapse
#print axioms YMMassGap.ScaleAnomaly.submersion_bloch_diamagnetic_lower
#print axioms YMMassGap.ScaleAnomaly.submersion_bloch_dirichlet_gap_all_k
#print axioms YMMassGap.ScaleAnomaly.sqrt_four_sub_sharp_amgm
#print axioms YMMassGap.ScaleAnomaly.dual_thomson_sharp_concave_beta_uv
#print axioms YMMassGap.ScaleAnomaly.dual_thomson_sharp_order3_beta_uv
#print axioms YMMassGap.ScaleAnomaly.dual_thomson_neumann_flow_telescoping
#print axioms YMMassGap.ScaleAnomaly.dual_thomson_sharp_orderP_beta_uv
#print axioms YMMassGap.ScaleAnomaly.dual_thomson_sharp_gate1_u1_obstruction
#print axioms YMMassGap.ScaleAnomaly.dual_thomson_sharp_to_af_continuum_gap
#print axioms YMMassGap.ScaleAnomaly.dual_thomson_sharp_order3_to_af_continuum_gap
#print axioms YMMassGap.ScaleAnomaly.dual_thomson_sharp_to_two_loop_master_gap
#print axioms YMMassGap.ScaleAnomaly.dual_thomson_sharp_order3_to_two_loop_master_gap
#print axioms YMMassGap.ScaleAnomaly.dual_thomson_sharp_orderP_to_af_continuum_gap
#print axioms YMMassGap.ScaleAnomaly.dual_thomson_sharp_orderP_to_two_loop_master_gap
#print axioms YMMassGap.ScaleAnomaly.su2_uv_rg_general_trapping_cone_and_scaling
#print axioms YMMassGap.ScaleAnomaly.su2_cAF_enclosure
#print axioms YMMassGap.ScaleAnomaly.su2_two_loop_4D2_enclosure
#print axioms YMMassGap.ScaleAnomaly.brillouin_submersion_certified_B385
#print axioms YMMassGap.ScaleAnomaly.brillouin_submersion_B385_continuum_gap
#print axioms YMMassGap.ScaleAnomaly.brillouin_submersion_uv_collapse_master

-- Module 26: Unconditional Bare 4D SU(2) Wilson Disintegration, Free-Energy Bounds,
-- Continuous-BZ Horizontal Hessian Gap (142/100), & Two-Region Peierls UV Bridge at B = 385/100
#print axioms YMMassGap.ScaleAnomaly.coarseStraightMap4_continuous_and_gauge_covariant
#print axioms YMMassGap.ScaleAnomaly.su2VonMisesKernel_continuous
#print axioms YMMassGap.ScaleAnomaly.su2VonMisesKernel_pos
#print axioms YMMassGap.ScaleAnomaly.su2VonMisesKernel_inv
#print axioms YMMassGap.ScaleAnomaly.su2VonMisesKernel_conj
#print axioms YMMassGap.ScaleAnomaly.su2VMNorm_pos
#print axioms YMMassGap.ScaleAnomaly.bare_wilson4D_exact_soft_blocking_disintegration
#print axioms YMMassGap.ScaleAnomaly.integral_su2Haar_normTrace_eq
#print axioms YMMassGap.ScaleAnomaly.su2VMNorm_and_mean_eq_weyl
#print axioms YMMassGap.ScaleAnomaly.su2Z1_elementary_sandwich
#print axioms YMMassGap.ScaleAnomaly.wilsonDefPartition4_pos
#print axioms YMMassGap.ScaleAnomaly.wilson4D_expected_defect_le_free_energy_slope
#print axioms YMMassGap.ScaleAnomaly.wilson4D_peierls_bogoliubov_free_energy
#print axioms YMMassGap.ScaleAnomaly.wilson4D_twelve_color_jensen_free_energy_lower
#print axioms YMMassGap.ScaleAnomaly.wilson4D_unconditional_bounds_at_385
#print axioms YMMassGap.ScaleAnomaly.submersion_bloch_horizontal_hessian_gap_all_k
#print axioms YMMassGap.ScaleAnomaly.literal_4d_ape2_smallfield_weitzenbock_floor_unconditional
#print axioms YMMassGap.ScaleAnomaly.literal_4d_lattice_submersion_m_matrix_and_gate1
#print axioms YMMassGap.ScaleAnomaly.two_region_dual_thomson_beats_af
#print axioms YMMassGap.ScaleAnomaly.two_region_peierls_tolerance_of_exp
#print axioms YMMassGap.ScaleAnomaly.bare_wilson_B385_weitzenbock_and_full_bz_cert
#print axioms YMMassGap.ScaleAnomaly.bare_wilson_B385_two_region_continuum_gap
#print axioms YMMassGap.ScaleAnomaly.bare_wilson_uv_385_unconditional_master

-- Module 27: Mount Olympus Top-Bound Campaign — Periodic Link-RP, 4D Polymer Chessboard,
-- Unconditional Local Peierls Bounds (β ≥ 8, 10, 12, 15), 7-Color Cellular Stars, dGTG L = 7,
-- & Certified `[8, ∞)` / `[15, ∞)` → `3.85` Weak-Coupling RG Bridge
#print axioms YMMassGap.ScaleAnomaly.wilson4D_periodic_link_reflection_positive
#print axioms YMMassGap.ScaleAnomaly.abstract_periodic_chessboard_1d
#print axioms YMMassGap.ScaleAnomaly.wilson4D_polymer_chessboard_bound
#print axioms YMMassGap.ScaleAnomaly.su2Z1_upper_all_pos
#print axioms YMMassGap.ScaleAnomaly.su2DefI1_lower_ge32
#print axioms YMMassGap.ScaleAnomaly.su2_red_site_decimation_le
#print axioms YMMassGap.ScaleAnomaly.peeling_haar_integral_eq
#print axioms YMMassGap.ScaleAnomaly.su2_2d_spin_redblack_decimation_upper
#print axioms YMMassGap.ScaleAnomaly.su2_2d_pure_gauge_upper
#print axioms YMMassGap.ScaleAnomaly.wilson4D_five_plane_redblack_upper
#print axioms YMMassGap.ScaleAnomaly.wilson4D_local_polymer_peierls_bound
#print axioms YMMassGap.ScaleAnomaly.wilson4D_local_peierls_certified_8_10_12_15
#print axioms YMMassGap.ScaleAnomaly.torus_cellular_star_color7_plaquette_disjoint
#print axioms YMMassGap.ScaleAnomaly.wilson4D_color7_star_action_factorization
#print axioms YMMassGap.ScaleAnomaly.dgtg_color_overlap_budget
#print axioms YMMassGap.ScaleAnomaly.dgtg_7color_star_overlap_budget
#print axioms YMMassGap.ScaleAnomaly.olympus_7color_lyapunov_flexibility_separation
#print axioms YMMassGap.ScaleAnomaly.dgtg_local_to_global_defect_decoupling
#print axioms YMMassGap.ScaleAnomaly.olympus_top_bound_certified_regimes_8_10_15
#print axioms YMMassGap.ScaleAnomaly.olympus_B15_unconditional_peierls_beats_margin
#print axioms YMMassGap.ScaleAnomaly.olympus_top_bound_two_region_continuum_gap
#print axioms YMMassGap.ScaleAnomaly.olympus_finite_step_rg_bridge_15_to_8_to_385
#print axioms YMMassGap.ScaleAnomaly.top_bound_olympus_master

-- Module 28: Unconditional Rung 1 (Literal 4D Bare-Wilson Bochner-Bakry-Emery-Brascamp-Lieb & Small-Field Gap)
-- & Rung 2 (Non-Perturbative Curved-Manifold S^3 Dual-Thomson Contraction Beating 4D AF vs. Gate-1 U(1) ≅ S^1)
#print axioms YMMassGap.ScaleAnomaly.su2Haar_integral_leftDeriv_eq_zero
#print axioms YMMassGap.ScaleAnomaly.su2Haar_ibp_boltzmann
#print axioms YMMassGap.ScaleAnomaly.configHaar4_integral_linkLeftDeriv_eq_zero
#print axioms YMMassGap.ScaleAnomaly.configHaar4_ibp_boltzmann
#print axioms YMMassGap.ScaleAnomaly.su2_leftDeriv_bracket_coords
#print axioms YMMassGap.ScaleAnomaly.config4_s3_bochner_bakry_emery_poincare_and_bl
#print axioms YMMassGap.ScaleAnomaly.s3_haar_jacobian_strict_log_convex_vs_u1
#print axioms YMMassGap.ScaleAnomaly.wilson4D_plaquette_exact_second_variation
#print axioms YMMassGap.ScaleAnomaly.coarseStraightMap4_pin_exact_second_variation
#print axioms YMMassGap.ScaleAnomaly.torus4D_discrete_bloch_parseval_horizontal_gap
#print axioms YMMassGap.ScaleAnomaly.wilson4D_literal_smallfield_bakry_emery_hessian_floor
#print axioms YMMassGap.ScaleAnomaly.su2_vmf_coarse_grad_eq_cov
#print axioms YMMassGap.ScaleAnomaly.su2_poly_dual_thomson_exact_div
#print axioms YMMassGap.ScaleAnomaly.su2_vmf_exact_moments_and_dual_thomson_cert
#print axioms YMMassGap.ScaleAnomaly.su2_2link_straight_block_dual_thomson_beats_af
#print axioms YMMassGap.ScaleAnomaly.u1_s1_coarse_contraction_no_linear_drop
#print axioms YMMassGap.ScaleAnomaly.condWilsonExpect4_coarse_deriv_eq_cov
#print axioms YMMassGap.ScaleAnomaly.condWilson4D_literal_dual_thomson_bound
#print axioms YMMassGap.ScaleAnomaly.rung2_4d_su2_submersion_beats_af_vs_u1
#print axioms YMMassGap.ScaleAnomaly.rung1_rung2_bare_wilson_master

-- Module 29: Coupled 4D Step 2 & Step 3 Breakthroughs — Zero-Newton Cell-Tree Coordinates,
-- Zero-Gribov-Horizon Diamagnetic Floor, Degree-3 Sylvester-Lyapunov Cancellation,
-- & Un-Truncated Local-Cutoff Split-Gap Peierls Dual-Thomson
#print axioms YMMassGap.ScaleAnomaly.cellTreeGauge4_corner
#print axioms YMMassGap.ScaleAnomaly.fixCellTree4_tree_eq_one
#print axioms YMMassGap.ScaleAnomaly.cellTreeGauge4_gaugeTransform
#print axioms YMMassGap.ScaleAnomaly.card_cellTreeLinks4
#print axioms YMMassGap.ScaleAnomaly.cellTreeGauge4_fixes_tree_and_res_gauge_inv
#print axioms YMMassGap.ScaleAnomaly.torus4D_covariant_res_gauge_laplacian_no_gribov
#print axioms YMMassGap.ScaleAnomaly.coupled_4d_degree3_sylvester_flux_cancellation
#print axioms YMMassGap.ScaleAnomaly.condWilson4D_centered_dual_thomson_bound
#print axioms YMMassGap.ScaleAnomaly.coupled_4d_step2_finite_beta_af_beat_cert
#print axioms YMMassGap.ScaleAnomaly.smoothRamp01_bounds
#print axioms YMMassGap.ScaleAnomaly.smoothRamp01_continuous
#print axioms YMMassGap.ScaleAnomaly.smoothRamp01Deriv_continuous
#print axioms YMMassGap.ScaleAnomaly.smoothRamp01_eq_one_of_le
#print axioms YMMassGap.ScaleAnomaly.smoothRamp01_eq_zero_of_ge
#print axioms YMMassGap.ScaleAnomaly.smoothRamp01Deriv_eq_zero_of_le
#print axioms YMMassGap.ScaleAnomaly.smoothRamp01Deriv_eq_zero_of_ge
#print axioms YMMassGap.ScaleAnomaly.smoothRamp01Deriv_abs_le
#print axioms YMMassGap.ScaleAnomaly.smoothRamp01_hasDerivAt
#print axioms YMMassGap.ScaleAnomaly.localPlaqCutoff4_properties
#print axioms YMMassGap.ScaleAnomaly.condWilson4D_local_cutoff_large_field_dual_thomson
#print axioms YMMassGap.ScaleAnomaly.step3_untruncated_local_cutoff_peierls_beats_af
#print axioms YMMassGap.ScaleAnomaly.coupled_4d_step2_step3_master
#print axioms YMMassGap.ScaleAnomaly.coupled_4d_step2_step3_large_volume
#print axioms YMMassGap.ScaleAnomaly.CoarseFlux.cond_flux_bound
#print axioms YMMassGap.ScaleAnomaly.CoarseFlux.cond_flux_bound_exact
#print axioms YMMassGap.ScaleAnomaly.CoarseFlux.cond_full_gradient_bound
#print axioms YMMassGap.ScaleAnomaly.CoarseFlux.tot_smooth
#print axioms YMMassGap.ScaleAnomaly.CoarseFlux.one_link_no_gap
#print axioms YMMassGap.ScaleAnomaly.CoarseFlux.two_link_no_gap
#print axioms YMMassGap.ScaleAnomaly.CoarseFlux.drop_beats_af
#print axioms YMMassGap.ScaleAnomaly.CoarseFlux.two_link_u1
