import ym_mass_gap.multiscale_polymer

-- Module 1: Site-Pinning Complex Kotecký–Preiss & Schwarz Exponential Finite-Size Defect
#print axioms YMMassGap.MultiscalePolymer.polymerZ_site_pin
#print axioms YMMassGap.MultiscalePolymer.kp_ratio_bound
#print axioms YMMassGap.MultiscalePolymer.kp_ne_zero
#print axioms YMMassGap.MultiscalePolymer.kp_avoid_ratio_le
#print axioms YMMassGap.MultiscalePolymer.norm_clog_one_add_le
#print axioms YMMassGap.MultiscalePolymer.exp_kpLog
#print axioms YMMassGap.MultiscalePolymer.norm_kpLog_le
#print axioms YMMassGap.MultiscalePolymer.differentiableOn_kpLog
#print axioms YMMassGap.MultiscalePolymer.kpLog_eq_clog_of_path
#print axioms YMMassGap.MultiscalePolymer.polymerZ_disjoint_union
#print axioms YMMassGap.MultiscalePolymer.kpLog_disjoint_union
#print axioms YMMassGap.MultiscalePolymer.kpLog_ofReal
#print axioms YMMassGap.MultiscalePolymer.kpLog_sub_subset_le
#print axioms YMMassGap.MultiscalePolymer.kpLog_eq_sum_kpCluster
#print axioms YMMassGap.MultiscalePolymer.kpCluster_eq_zero_of_disconnected
#print axioms YMMassGap.MultiscalePolymer.kpCluster_small_bound
#print axioms YMMassGap.MultiscalePolymer.schwarz_annulus_bound
#print axioms YMMassGap.MultiscalePolymer.kp_defect_exp_decay
#print axioms YMMassGap.MultiscalePolymer.kp_defect_cauchy_deriv

-- Module 2: Exact Gauge-Covariant Balaban Block-Spin Coarse-Graining on 4D Tori
#print axioms YMMassGap.MultiscalePolymer.integral_links_prod
#print axioms YMMassGap.MultiscalePolymer.integral_kernel_shift
#print axioms YMMassGap.MultiscalePolymer.blockKernel_integral_eq_one
#print axioms YMMassGap.MultiscalePolymer.complex_block_spin_identity
#print axioms YMMassGap.MultiscalePolymer.fluctWeight_entire
#print axioms YMMassGap.MultiscalePolymer.hol_gaugeTransform
#print axioms YMMassGap.MultiscalePolymer.energy_gauge_invariant
#print axioms YMMassGap.MultiscalePolymer.links_gaugeTransform_measurePreserving
#print axioms YMMassGap.MultiscalePolymer.fluctWeight_gauge_invariant
#print axioms YMMassGap.MultiscalePolymer.pathProd_gaugeTransform
#print axioms YMMassGap.MultiscalePolymer.torusBlockTransport_gaugeCovariant
#print axioms YMMassGap.MultiscalePolymer.torus_exact_blocking
#print axioms YMMassGap.MultiscalePolymer.torus_multiscale_blocking

-- Module 3: One-Scale L -> 2L Polymer RG Contraction & Universal Curvature Scaling
#print axioms YMMassGap.MultiscalePolymer.polymerZ_intra_inter_exact
#print axioms YMMassGap.MultiscalePolymer.renormActivity_norm_le
#print axioms YMMassGap.MultiscalePolymer.one_scale_kp_contraction
#print axioms YMMassGap.MultiscalePolymer.one_scale_4d_self_reproducing
#print axioms YMMassGap.MultiscalePolymer.multiscale_kp_induction
#print axioms YMMassGap.MultiscalePolymer.curvature_rg_enters_universal_basin
#print axioms YMMassGap.MultiscalePolymer.curvature_asymptotic_scaling_length
#print axioms YMMassGap.MultiscalePolymer.abelian_never_enters_basin

-- Module 4: Clay Multiscale Polymer Assembly Across All Compact Simple Groups
#print axioms YMMassGap.MultiscalePolymer.clay_adjoint_multiscale_blocking
#print axioms YMMassGap.MultiscalePolymer.path_of_kp_polymer
#print axioms YMMassGap.MultiscalePolymer.test_of_kp_mass_margin
#print axioms YMMassGap.MultiscalePolymer.refinement_of_multiscale_kp
#print axioms YMMassGap.MultiscalePolymer.response_bound_of_kp_cauchy
#print axioms YMMassGap.MultiscalePolymer.clay_problem_of_multiscale_polymer

-- Module 5: Closed-Surface 4D Polymer Basin, Center-Twist Blocking, & Weak-Coupling Anchor
#print axioms YMMassGap.MultiscalePolymer.one_scale_4d_closed_surface_kp
#print axioms YMMassGap.MultiscalePolymer.one_scale_4d_area_scaling_surface_kp
#print axioms YMMassGap.MultiscalePolymer.closed_surface_threshold_strictly_sharper
#print axioms YMMassGap.MultiscalePolymer.exact_blocking_preserves_twist_ratio
#print axioms YMMassGap.MultiscalePolymer.center_invariant_kernel_twist_commutes
#print axioms YMMassGap.MultiscalePolymer.weak_coupling_passes_of_single_scale_kp_anchor

-- Module 6: Multi-Plaquette Non-Local Stability & Middle-Window Closed-Surface KP Budget
#print axioms YMMassGap.MultiscalePolymer.kpMargin_of_nonlocal_perturbation
#print axioms YMMassGap.MultiscalePolymer.one_scale_4d_multiplaquette_middle_window_kp
#print axioms YMMassGap.MultiscalePolymer.one_scale_4d_area_multiplaquette_kp
#print axioms YMMassGap.MultiscalePolymer.additive_multiplaquette_kp_stability
#print axioms YMMassGap.MultiscalePolymer.multiplaquette_budget_numerical_slack
