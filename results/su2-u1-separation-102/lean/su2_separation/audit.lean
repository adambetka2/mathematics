module

public import su2_separation.certificate

/-!
# Axiom Audit for `su2_separation`

Verifies that every theorem in the `su2_separation` formalization depends only on
standard Lean 4 axioms (`[propext, Classical.choice, Quot.sound]`) with zero `sorry`.
-/

#print axioms SU2Separation.chi_mul_sin
#print axioms SU2Separation.abs_chi_le
#print axioms SU2Separation.abs_chi_even_le
#print axioms SU2Separation.abs_dim_chi_even_le
#print axioms SU2Separation.exact_om1_table
#print axioms SU2Separation.exact_om2_table
#print axioms SU2Separation.exact_t3_table
#print axioms SU2Separation.refutation_sqrt_three_halves
#print axioms SU2Separation.pointwise_even_q_domination
#print axioms SU2Separation.case2_t1_odd_q_bound
#print axioms SU2Separation.case3_t2_22_q1_bound
#print axioms SU2Separation.case4_t2_13_q1_bound
#print axioms SU2Separation.mixed_spin_k2_k3_spot_checks
#print axioms SU2Separation.universal_s3_peeling_full
#print axioms SU2Separation.universal_s3_peeling_2ns
#print axioms SU2Separation.universal_s3_peeling_1ns
#print axioms SU2Separation.fNs_le_twelve_pow
#print axioms SU2Separation.cExact_ratio_le_quarter_pow
#print axioms SU2Separation.p4State_le_asymp
#print axioms SU2Separation.p4State_t1_t2_ratios
#print axioms SU2Separation.s3_monomial_domination
#print axioms SU2Separation.two_channel_root_odd_bound
#print axioms SU2Separation.jump_graph_card
#print axioms SU2Separation.jump_graph_q3_free
#print axioms SU2Separation.jump_graph_max_degree
#print axioms SU2Separation.vhi_ulo_split_sound
#print axioms SU2Separation.post_fixed_point_le
#print axioms SU2Separation.wigner6j_exact_values
#print axioms SU2Separation.wigner6j_strict_suppression
#print axioms SU2Separation.besselSum_le_exp_upper
#print axioms SU2Separation.bessel_tail_le_two_mul_term
#print axioms SU2Separation.bessel_ratios_at_102
#print axioms SU2Separation.u1_continuous_credit_reduction
#print axioms SU2Separation.abelian_box_lower_bound
#print axioms SU2Separation.abelian_low_credit_cutoff
#print axioms SU2Separation.typed_credit_kp_of_contraction
#print axioms SU2Separation.typed_credit_holomorphic_free_energy
#print axioms SU2Separation.typed_credit_slack_stability
#print axioms SU2Separation.uniform_credit_exp_decay
#print axioms SU2Separation.su2_102_separation_master
