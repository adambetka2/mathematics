import su2_separation

/-!
# Axiom Audit for `su2_separation`

Verifies that every public theorem across all 16 modules of `Res_su2_separation` depends only on
standard Lean 4 axioms (`[propext, Classical.choice, Quot.sound]`) with zero `sorry` and zero
`native_decide` (`Lean.ofReduceBool` / `Lean.trustCompiler`).
-/

-- 1. characters.lean (16)
#print axioms SU2Separation.chi_mul_sin
#print axioms SU2Separation.chi_succ_eq
#print axioms SU2Separation.abs_chi_le
#print axioms SU2Separation.chi_even_step
#print axioms SU2Separation.abs_chi_even_le
#print axioms SU2Separation.abs_dim_chi_even_le
#print axioms SU2Separation.chi_two_mul
#print axioms SU2Separation.exact_om1_table
#print axioms SU2Separation.exact_om2_table
#print axioms SU2Separation.exact_t3_table
#print axioms SU2Separation.refutation_sqrt_three_halves
#print axioms SU2Separation.pointwise_even_q_domination
#print axioms SU2Separation.case2_t1_odd_q_bound
#print axioms SU2Separation.case3_t2_22_q1_bound
#print axioms SU2Separation.case4_t2_13_q1_bound
#print axioms SU2Separation.mixed_spin_k2_k3_spot_checks

-- 2. peeling.lean (13)
#print axioms SU2Separation.universal_s3_peeling_full
#print axioms SU2Separation.universal_s3_peeling_2ns
#print axioms SU2Separation.universal_s3_peeling_1ns
#print axioms SU2Separation.fNs_le_twelve_pow
#print axioms SU2Separation.cExact_ratio_le_quarter_pow
#print axioms SU2Separation.p4State_le_asymp
#print axioms SU2Separation.p4State_closed_forms
#print axioms SU2Separation.p4State_mono
#print axioms SU2Separation.p4State_step_ratio_t2
#print axioms SU2Separation.minkowski_box_max_bound
#print axioms SU2Separation.p4State_t1_t2_ratios
#print axioms SU2Separation.s3_monomial_domination
#print axioms SU2Separation.two_channel_root_odd_bound

-- 3. geometry.lean (9)
#print axioms SU2Separation.jump_graph_card
#print axioms SU2Separation.jump_graph_q3_free
#print axioms SU2Separation.jump_graph_max_degree
#print axioms SU2Separation.jump_graph_L3_card
#print axioms SU2Separation.jump_graph_L3_q3_free
#print axioms SU2Separation.jump_graph_L3_degree_and_bipartite
#print axioms SU2Separation.vhi_ulo_split_sound
#print axioms SU2Separation.post_fixed_point_le
#print axioms SU2Separation.fin_post_fixed_point_le

-- 4. wigner6j.lean (9)
#print axioms SU2Separation.wigner6j_exact_values
#print axioms SU2Separation.wigner6j_strict_suppression
#print axioms SU2Separation.besselTerm_le_exp_term
#print axioms SU2Separation.besselSum_le_exp_upper
#print axioms SU2Separation.bessel_tail_le_two_mul_term
#print axioms SU2Separation.bessel_ratios_at_102
#print axioms SU2Separation.u1_continuous_credit_reduction
#print axioms SU2Separation.abelian_box_lower_bound
#print axioms SU2Separation.abelian_low_credit_cutoff

-- 5. certificate.lean (5)
#print axioms SU2Separation.typed_credit_kp_of_contraction
#print axioms SU2Separation.typed_credit_holomorphic_free_energy
#print axioms SU2Separation.typed_credit_slack_stability
#print axioms SU2Separation.uniform_credit_exp_decay
#print axioms SU2Separation.su2_102_separation_master

-- 6. su2_haar.lean (9)
#print axioms SU2Separation.integral_su2Haar_class_eq_weyl
#print axioms SU2Separation.su2Char_orthonormal_haar
#print axioms SU2Separation.chebyshevU_clebsch_gordan
#print axioms SU2Separation.su2Char_clebsch_gordan
#print axioms SU2Separation.su2Char_triple_haar
#print axioms SU2Separation.su2Char_conv_haar
#print axioms SU2Separation.su2_wilson_boltzmann_char_expansion
#print axioms SU2Separation.su2_wilson_boltzmann_bessel_expansion
#print axioms SU2Separation.su2_k4_tetrahedron_fundamental_haar

-- 7. wilson_bridge.lean (5)
#print axioms SU2Separation.sum_typedCredit_torus
#print axioms SU2Separation.typed_kp_defect_exp_decay
#print axioms SU2Separation.explicit_box_threshold_102
#print axioms SU2Separation.wilson_rectDefect_of_stride3_rep
#print axioms SU2Separation.wilson_102_transferGap_of_stride3_rep

-- 8. section0_1_cert.lean (19)
#print axioms SU2Separation.cos_pow_mul_cos_integral
#print axioms SU2Separation.su2BesselI_eq_tsum_besselTerm
#print axioms SU2Separation.su2BesselI_ge_besselSum
#print axioms SU2Separation.su2BesselI_le_besselSum_add_two_term
#print axioms SU2Separation.su2BesselI_le_exp_upper
#print axioms SU2Separation.su2BesselI_mono
#print axioms SU2Separation.literal_su2_u1_bessel_enclosures_102
#print axioms SU2Separation.holder_decoupling_ennreal
#print axioms SU2Separation.holder_decoupling_real
#print axioms SU2Separation.holder_decoupling_seven
#print axioms SU2Separation.lp_5mom_dual_sound
#print axioms SU2Separation.bessel_ratio_subinterval_le
#print axioms SU2Separation.boxL4_link_plaq_counts
#print axioms SU2Separation.bdry_link_istar_blocks_disjoint
#print axioms SU2Separation.col4_plaquette_proper
#print axioms SU2Separation.bdry_link_4x7_coloring_valid
#print axioms SU2Separation.bollobas_leader_cmBL_cert
#print axioms SU2Separation.box_bipartite
#print axioms SU2Separation.box_common_neighbors_le_two

-- 9. section2_3_cert.lean (12)
#print axioms SU2Separation.collatz_wielandt_pow_bound
#print axioms SU2Separation.minkowski_two_case_shift_sound
#print axioms SU2Separation.open_ear_9orbit_post_fixed_point_102
#print axioms SU2Separation.section2_2ch_perron_cert_102
#print axioms SU2Separation.collatz_wielandt_9orbit_k1_cert_102
#print axioms SU2Separation.wigner6jSq_fin3_eq_nat36
#print axioms SU2Separation.k4_fin3_poly_cert
#print axioms SU2Separation.su2_exact_6j_bare_contraction_102
#print axioms SU2Separation.u1_kirchhoff_poly_cert
#print axioms SU2Separation.u1_l4_divergence_at_102
#print axioms SU2Separation.abelianized_su2_global_failure_at_102
#print axioms SU2Separation.su2_102_complete_separation_bridge

-- 10. mayer_expansion.lean (9)
#print axioms SU2Separation.wilsonActionRect_eq_sum_boxAction
#print axioms SU2Separation.wilsonWeightRect_eq_prod_boxWeight
#print axioms SU2Separation.Z_bulk_pos
#print axioms SU2Separation.wilsonPartitionRect_eq_integral_prod_boxZtilde
#print axioms SU2Separation.localBoxZtilde_div_Zbulk_eq_sum_disjoint
#print axioms SU2Separation.mayer_hne
#print axioms SU2Separation.mayer_hZ
#print axioms SU2Separation.mayer_hmatch
#print axioms SU2Separation.wilson_102_transferGap_of_mayer_contraction

-- 11. section1_kernel_cert.lean (9)
#print axioms SU2Separation.su2BesselI_ratio_two_one_mono
#print axioms SU2Separation.su2BesselI_ratio_step2_mono
#print axioms SU2Separation.su2BesselI_ratio_mono
#print axioms SU2Separation.besselScaled16_sound
#print axioms SU2Separation.section1_lp5_all18_cert_102
#print axioms SU2Separation.abs_chebyshevU_cos_le
#print axioms SU2Separation.pow_sub_pow_abs_le
#print axioms SU2Separation.sq4_tail_le_1e11
#print axioms SU2Separation.section1_sq4_all15_cert_102

-- 12. section2_analytic_cert.lean (13)
#print axioms SU2Separation.chebyshevU_cos_eq_chi
#print axioms SU2Separation.su2Char_eq_chi_arccos
#print axioms SU2Separation.su2Haar_even_spin_L2_dom
#print axioms SU2Separation.su2Haar_sq_integral_evalVec
#print axioms SU2Separation.su2Haar_cgProdVec_eval
#print axioms SU2Separation.gauss_chebyshev_exact
#print axioms SU2Separation.gauss_chebyshev_weyl_exact
#print axioms SU2Separation.gauss_chebyshev_k3_exact
#print axioms SU2Separation.p4State_mono_all_t
#print axioms SU2Separation.p4State_le_lim_all_t
#print axioms SU2Separation.p4State_step_ratio_all_t
#print axioms SU2Separation.box_max_linear_cert_sound
#print axioms SU2Separation.two_channel_pf_spectral

-- 13. sharp_1026.lean (14)
#print axioms SU2Separation.sharp_com_universal_k_ge_4_reduction
#print axioms SU2Separation.sharp_com_t1_cert
#print axioms SU2Separation.sharp_com_t2_cert
#print axioms SU2Separation.sharp_com_t3_cert
#print axioms SU2Separation.sharp_com_exact_extremals
#print axioms SU2Separation.fe_upward_split_upper_bound
#print axioms SU2Separation.exact_dfs_superset_split_sound
#print axioms SU2Separation.literal_su2_u1_bessel_enclosures_1026
#print axioms SU2Separation.su2_exact_6j_bare_contraction_1026
#print axioms SU2Separation.u1_l4_divergence_at_1026
#print axioms SU2Separation.abelianized_su2_global_failure_at_1026
#print axioms SU2Separation.explicit_box_threshold_1026
#print axioms SU2Separation.wilson_1026_transferGap_of_stride3_rep
#print axioms SU2Separation.su2_1026_complete_separation_bridge

-- 14. frontier_1045.lean (23)
#print axioms SU2Separation.bipartite_no_same_layer_edge
#print axioms SU2Separation.bfs_zero_root_chord
#print axioms SU2Separation.bfs_zero_first_child_chord
#print axioms SU2Separation.bfs_first_active_slot_partition
#print axioms SU2Separation.bfs_two_source_zero_endpoint_chord
#print axioms SU2Separation.jump_graph_box_bfs_zero_chords
#print axioms SU2Separation.universal_s3_peeling_full_cs
#print axioms SU2Separation.universal_s3_peeling_2ns_sharp
#print axioms SU2Separation.universal_s3_peeling_1ns_sharp
#print axioms SU2Separation.sharp_peeling_factors_le_legacy
#print axioms SU2Separation.p4StateSharp_le_asymp
#print axioms SU2Separation.p4StateSharp_closed_forms
#print axioms SU2Separation.p4StateSharpReal_eq_comb_t123
#print axioms SU2Separation.p4StateSharp_mono_all_t
#print axioms SU2Separation.p4StateSharp_le_lim_all_t
#print axioms SU2Separation.p4StateSharp_step_ratio_all_t
#print axioms SU2Separation.literal_su2_u1_bessel_enclosures_1045
#print axioms SU2Separation.su2_exact_6j_bare_contraction_1045
#print axioms SU2Separation.u1_l4_divergence_at_1045
#print axioms SU2Separation.abelianized_su2_global_failure_at_1045
#print axioms SU2Separation.explicit_box_threshold_1045
#print axioms SU2Separation.wilson_1045_transferGap_of_stride3_rep
#print axioms SU2Separation.su2_1045_complete_separation_bridge

-- 15. wilson_beta2_roadmap.lean (17)
#print axioms SU2Separation.wilsonTwoBoxDefect_eq
#print axioms SU2Separation.wilson_transferGap_of_4corner_tenth
#print axioms SU2Separation.wilson_transferGap_of_log2_threshold
#print axioms SU2Separation.wilson_transferGap_of_any_lt_log2
#print axioms SU2Separation.wilson_partition_exact_marginal_of_normalized_kernel
#print axioms SU2Separation.wilson_transferGap_of_coarse_kp_marginal
#print axioms SU2Separation.sstar_links_disjoint
#print axioms SU2Separation.sstar_plaquettes_disjoint
#print axioms SU2Separation.sstar_kills_every_3cube
#print axioms SU2Separation.sstar_unit_cell_exact_counts
#print axioms SU2Separation.sstar_K2222_graph_structure
#print axioms SU2Separation.literal_su2_u1_bessel_enclosures_beta2
#print axioms SU2Separation.u1_l4_divergence_at_beta2
#print axioms SU2Separation.abelianized_su2_global_failure_at_beta2
#print axioms SU2Separation.sstar_triangle_nonabelian_suppression_beta2
#print axioms SU2Separation.blocked_beta054_ir_headroom_and_enclosures
#print axioms SU2Separation.wilson_beta2_roadmap_master_bridge

-- 16. slab2x2_frontier.lean (26)
#print axioms SU2Separation.slabVertexFaceCount_eq_two
#print axioms SU2Separation.slab_unit_cell_exact_counts
#print axioms SU2Separation.slab_bipartite_and_bfs_zero_chords
#print axioms SU2Separation.slab_jump_graph_6_regular
#print axioms SU2Separation.slab_exact_Z_cancellation
#print axioms SU2Separation.slabP8_link_plaq_counts
#print axioms SU2Separation.slabP8_istar_blocks_disjoint
#print axioms SU2Separation.slabP8_col4_plaquette_proper
#print axioms SU2Separation.slabP8_4x8_coloring_valid
#print axioms SU2Separation.holder_decoupling_eight
#print axioms SU2Separation.ceilTwoSqrt_spec
#print axioms SU2Separation.wangWang_slab_chord_table
#print axioms SU2Separation.wangWang_slab_edges_le_five_halves
#print axioms SU2Separation.switch_reset_nonneg_relaxation_le
#print axioms SU2Separation.cross_face_tail_geom_bound
#print axioms SU2Separation.su2_z2_center_parity
#print axioms SU2Separation.literal_su2_u1_bessel_enclosures_114
#print axioms SU2Separation.u1_l4_divergence_at_114
#print axioms SU2Separation.abelianized_su2_global_failure_at_114
#print axioms SU2Separation.u1_slab_sec2_nb_rho_gt_three_114
#print axioms SU2Separation.u1_slab_fourier_allk2_identity
#print axioms SU2Separation.u1_slab_sec3_bare_divergence_at_114
#print axioms SU2Separation.explicit_slab_threshold_114
#print axioms SU2Separation.wilson_twoBoxDefect_of_slab2x2_rep
#print axioms SU2Separation.wilson_114_slab2x2_transferGap_of_rep
#print axioms SU2Separation.su2_114_slab2x2_complete_bridge
