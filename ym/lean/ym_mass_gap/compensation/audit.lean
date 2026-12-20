import ym_mass_gap.compensation

-- split.lean, flow.lean, controls.lean
#print axioms YMMassGap.Compensation.Branch.level_eq
#print axioms YMMassGap.Compensation.Branch.hellmann_feynman
#print axioms YMMassGap.Compensation.family_deriv
#print axioms YMMassGap.Compensation.Branch.level_split
#print axioms YMMassGap.Compensation.Branch.level_deriv
#print axioms YMMassGap.Compensation.split
#print axioms YMMassGap.Compensation.gap_deriv
#print axioms YMMassGap.Compensation.magnetic_eq
#print axioms YMMassGap.Compensation.electric_eq
#print axioms YMMassGap.Compensation.mass_split
#print axioms YMMassGap.Compensation.mass_deriv
#print axioms YMMassGap.Compensation.rate_of_fraction
#print axioms YMMassGap.Compensation.upper_flow
#print axioms YMMassGap.Compensation.lower_flow
#print axioms YMMassGap.Compensation.power_bound
#print axioms YMMassGap.Compensation.fraction_bound
#print axioms YMMassGap.Compensation.scaling_rate
#print axioms YMMassGap.Compensation.scaling_bound
#print axioms YMMassGap.Compensation.closing
#print axioms YMMassGap.Compensation.rankOne_symm
#print axioms YMMassGap.Compensation.crossing_gap
#print axioms YMMassGap.Compensation.crossing_electric
#print axioms YMMassGap.Compensation.crossing_magnetic
#print axioms YMMassGap.Compensation.crossing_cancels
#print axioms YMMassGap.Compensation.crossing_slope
#print axioms YMMassGap.Compensation.power_parts
#print axioms YMMassGap.Compensation.linear_parts
#print axioms YMMassGap.Compensation.harmonic_parts
#print axioms YMMassGap.Compensation.scalingLaw_deriv
#print axioms YMMassGap.Compensation.scaling_parts
#print axioms YMMassGap.Compensation.scalingLaw_exact
#print axioms YMMassGap.Compensation.ising_parts

-- strain.lean
#print axioms YMMassGap.Compensation.antisym_commutator_cancel
#print axioms YMMassGap.Compensation.LieFrame.strain_pointwise_identity
#print axioms YMMassGap.Compensation.LieFrame.weak_continuity_of_strong
#print axioms YMMassGap.Compensation.LieFrame.strain_identity
#print axioms YMMassGap.Compensation.LieFrame.divergence_free_strain_zero
#print axioms YMMassGap.Compensation.LieFrame.horizontal_strain_reduction
#print axioms YMMassGap.Compensation.LieFrame.eigenbranch_deriv_eq_strain
#print axioms YMMassGap.Compensation.LieFrame.envelope_strain_bounds
#print axioms YMMassGap.Compensation.LieFrame.strain_gap_lower_bound
#print axioms YMMassGap.Compensation.LieFrame.ground_state_pointwise
#print axioms YMMassGap.Compensation.LieFrame.ground_state_dirichlet_eq
#print axioms YMMassGap.Compensation.LieFrame.ground_state_strain_identity
#print axioms YMMassGap.Compensation.circle_ibp
#print axioms YMMassGap.Compensation.circle_strain_identity
#print axioms YMMassGap.Compensation.circle_divergence_free_strain_zero

-- dilation.lean
#print axioms YMMassGap.Compensation.gauge_ad_skew_adjoint
#print axioms YMMassGap.Compensation.dilation_radial_part
#print axioms YMMassGap.Compensation.dilation_divergence_part
#print axioms YMMassGap.Compensation.covariant_dilation_horizontal_strain
#print axioms YMMassGap.Compensation.covariant_dilation_strain_2d
#print axioms YMMassGap.Compensation.covariant_dilation_strain_3d
#print axioms YMMassGap.Compensation.covariant_dilation_strain_4d
#print axioms YMMassGap.Compensation.dilation_strain_dimension_dichotomy
#print axioms YMMassGap.Compensation.su2LeviCivita_antisymm
#print axioms YMMassGap.Compensation.su2LeftDeriv_qdot
#print axioms YMMassGap.Compensation.su2LeftDeriv_comp_qdot
#print axioms YMMassGap.Compensation.su2LeftDeriv_sq_qdot
#print axioms YMMassGap.Compensation.su2LeftDeriv_comm_qdot
#print axioms YMMassGap.Compensation.su2Laplacian_qdot_exact
#print axioms YMMassGap.Compensation.su2Laplacian_normTrace_exact
#print axioms YMMassGap.Compensation.su2Laplacian_normTrace_inv_exact
#print axioms YMMassGap.Compensation.su2_4d_plaquette_laplacian_exact
#print axioms YMMassGap.Compensation.su2_haar_ibp
#print axioms YMMassGap.Compensation.su2_plaquette_hessian_indefinite

-- wilson_flow_gap.lean
#print axioms YMMassGap.Compensation.su2_strong_coupling_anchor
#print axioms YMMassGap.Compensation.su2_wilson_strain_flow_propagation
#print axioms YMMassGap.Compensation.strainRate_fraction_inv
#print axioms YMMassGap.Compensation.strain_iff_surviving_fraction
#print axioms YMMassGap.Compensation.hamScalingStrain_eq_strainRateOfFraction
#print axioms YMMassGap.Compensation.ham_strain_to_scaling_law
#print axioms YMMassGap.Compensation.euclScalingStrain_propagation
#print axioms YMMassGap.Compensation.su2_critical_strain_rate_eq
#print axioms YMMassGap.Compensation.su2_asymptotic_scaling_of_strain_bound
#print axioms YMMassGap.Compensation.all_simple_groups_scaling_strain_criterion
#print axioms YMMassGap.Compensation.hasContinuousGap_paddedOpReal_le
#print axioms YMMassGap.Compensation.hasContinuousGap_paddedOpReal_smallMean
#print axioms YMMassGap.Compensation.strain_flow_to_continuum_gap_and_shear
#print axioms YMMassGap.Compensation.su2_strain_flow_to_continuum_gap_and_shear

-- models.lean
#print axioms YMMassGap.Compensation.strain_integral_diverges_at_critical_point
#print axioms YMMassGap.Compensation.no_bounded_strain_at_critical_point
#print axioms YMMassGap.Compensation.gaussian_continuity_exact
#print axioms YMMassGap.Compensation.gaussian_pointwise_strain_exact
#print axioms YMMassGap.Compensation.gaussian_flow_strain_exact
#print axioms YMMassGap.Compensation.on_rotor_mode_strain_exact
#print axioms YMMassGap.Compensation.on_rotor_sup_strain_uniform
#print axioms YMMassGap.Compensation.on_rotor_uv_compression
#print axioms YMMassGap.Compensation.on_rotor_asymptotic_freedom_fraction
#print axioms YMMassGap.Compensation.su2_one_plaquette_B_sos
#print axioms YMMassGap.Compensation.su2_one_plaquette_B_pos_def
#print axioms YMMassGap.Compensation.su2_one_plaquette_E_strong_gap
#print axioms YMMassGap.Compensation.su2_one_plaquette_2level_exact
