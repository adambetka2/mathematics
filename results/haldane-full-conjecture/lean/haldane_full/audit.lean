import haldane_full

-- 1. Universal 4-Corner Cross-Axis Purity Bootstrap & Zero-PF Casimir–Gap Theorem (1+1D)
#print axioms HaldaneFull.CrossAxisBootstrap.transfer_trace_rpow_bound
#print axioms HaldaneFull.CrossAxisBootstrap.SpinChain2D.subadditive_Z
#print axioms HaldaneFull.CrossAxisBootstrap.SpinChain2D.ground_energy_casimir_upper
#print axioms HaldaneFull.CrossAxisBootstrap.SpinChain2D.casimir_full_window_collapse
#print axioms HaldaneFull.CrossAxisBootstrap.SpinChain2D.four_corner_space_grow
#print axioms HaldaneFull.CrossAxisBootstrap.SpinChain2D.four_corner_time_grow
#print axioms HaldaneFull.CrossAxisBootstrap.SpinChain2D.dual_4corner_bootstrap_32
#print axioms HaldaneFull.CrossAxisBootstrap.SpinChain2D.dual_4corner_bootstrap_42
#print axioms HaldaneFull.CrossAxisBootstrap.SpinChain2D.single_box_4corner_casimir_criterion
#print axioms HaldaneFull.CrossAxisBootstrap.SpinChain2D.zero_pf_gap_tail_bound
#print axioms HaldaneFull.CrossAxisBootstrap.SpinChain2D.dual_sharp_log2_ceiling

-- 2. 100x 4D Yang–Mills Purity Bootstrap Upgrade (Gromov.Quantum.Thermal.Tori, ZERO extra axioms)
#print axioms HaldaneFull.YM4D4Corner.tori_thermal_power
#print axioms HaldaneFull.YM4D4Corner.tori_4corner_grow_first
#print axioms HaldaneFull.YM4D4Corner.tori_4corner_grow_second
#print axioms HaldaneFull.YM4D4Corner.tori_4corner_grow_third
#print axioms HaldaneFull.YM4D4Corner.tori_4corner_window_42
#print axioms HaldaneFull.YM4D4Corner.tori_4corner_criterion_42
#print axioms HaldaneFull.YM4D4Corner.tori_thermal_rpow
#print axioms HaldaneFull.YM4D4Corner.tori_c_per_site_anti
#print axioms HaldaneFull.YM4D4Corner.tori_endpoint_casimir
#print axioms HaldaneFull.YM4D4Corner.tori_casimir_k_slope_spatial_bound
#print axioms HaldaneFull.YM4D4Corner.tori_asymmetric_2t_box_criterion

-- 3. Universal Zero-Penalty S-Leg Spin-1 Ladder for ALL Integer Spins S >= 1
#print axioms HaldaneFull.SLegLadder.s_leg_coupling_quadratic_identity
#print axioms HaldaneFull.SLegLadder.s_leg_coupling_psd_iff
#print axioms HaldaneFull.SLegLadder.s_leg_stoquastic_and_rp_interval
#print axioms HaldaneFull.SLegLadder.perron_frobenius_symmetry_locking
#print axioms HaldaneFull.SLegLadder.perron_symmetry_gap_le_restricted
#print axioms HaldaneFull.SLegLadder.s_leg_maximal_spin_compression_slope

-- 4. Exact No-Go Negative Controls (Gapless Takhtajan–Babujian & Anisotropic XXZ Ladder)
#print axioms HaldaneFull.NegativeControls.takhtajan_babujian_exact_stoquastic
#print axioms HaldaneFull.NegativeControls.takhtajan_babujian_exact_rp_pd
#print axioms HaldaneFull.NegativeControls.xxz_ladder_stoquastic_and_rp_barrier

-- 5. Operator-Valued Block Schur-Complement Spectral & Thermal RG Compression
#print axioms HaldaneFull.SchurRG.block_schur_operator_lower_bound
#print axioms HaldaneFull.SchurRG.local_sum_operator_lower_bound
#print axioms HaldaneFull.SchurRG.courant_fischer_second_eigenvalue_gap_bound
#print axioms HaldaneFull.SchurRG.weyl_monotone_thermal_trace_bound
#print axioms HaldaneFull.SchurRG.ising_trash_sector_trace_bound
#print axioms HaldaneFull.SchurRG.dyadic_schur_rg_composition
#print axioms HaldaneFull.SchurRG.temple_ground_energy_lower_bound
#print axioms HaldaneFull.SchurRG.weyl_excited_m_state_tail_bound
#print axioms HaldaneFull.SchurRG.weyl_excited_thermal_excess_bound

-- 6. Space-Time Symmetric D2-Twisted Purity Bootstrap, Sharp Casimir Bounds & Asymmetric r_x=2 Collapse
#print axioms HaldaneFull.D2TwistedBootstrap.SpinChain2D.ground_energy_per_site_mono
#print axioms HaldaneFull.D2TwistedBootstrap.SpinChain2D.ground_energy_endpoint_casimir
#print axioms HaldaneFull.D2TwistedBootstrap.SpinChain2D.casimir_k_slope_spatial_bound
#print axioms HaldaneFull.D2TwistedBootstrap.SpinChain2D.sharp_single_box_4corner_criterion
#print axioms HaldaneFull.D2TwistedBootstrap.direct_sum_sector_spinchain2d
#print axioms HaldaneFull.D2TwistedBootstrap.SpinChain2D.asymmetric_4corner_bootstrap_24
#print axioms HaldaneFull.D2TwistedBootstrap.SpinChain2D.schur_rg_m_state_4corner_gap

-- 7. All-Integer-S Unified Lattice Geometry, S^2 Curvature Shield & Haldane AF Scaling
#print axioms HaldaneFull.AllIntegerSGeometry.integer_spin_d2_parity_iff
#print axioms HaldaneFull.AllIntegerSGeometry.heisenberg_aklt_dominance_all_S
#print axioms HaldaneFull.AllIntegerSGeometry.heisenberg_bond_strict_convex_all_S
#print axioms HaldaneFull.AllIntegerSGeometry.takhtajan_babujian_bond_strict_concave_all_S
#print axioms HaldaneFull.AllIntegerSGeometry.spin2_takhtajan_babujian_polynomial_and_rp_spectrum
#print axioms HaldaneFull.AllIntegerSGeometry.s2_vs_s1_liouville_curvature_shield
#print axioms HaldaneFull.AllIntegerSGeometry.haldane_o3_multiscale_stiffness_af_scaling
#print axioms HaldaneFull.AllIntegerSGeometry.xxz_s1_frozen_stiffness_no_af_exit
