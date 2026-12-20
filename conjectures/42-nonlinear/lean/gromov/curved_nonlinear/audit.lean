import gromov.curved_nonlinear

/-!
Axiom and definition audit for `42-curved-nonlinear` (`Gromov.CurvedNonlinear`).
Every `#print axioms` below must report only subsets of `[propext, Classical.choice, Quot.sound]`.
-/

#print Gromov.CurvedNonlinear.CurvedLocallyOpen
#print Gromov.CurvedNonlinear.CurvedLifts
#print Gromov.CurvedNonlinear.curvedRemainder
#print Gromov.CurvedNonlinear.sharpLoss
#print Gromov.CurvedNonlinear.DenomMargin
#print Gromov.CurvedNonlinear.NonlinearCase42

/-! ### 1. Curved smooth Taylor remainder & sharp Nash-Moser clock -/
#print axioms Gromov.CurvedNonlinear.ShiftGrowth.comp_exists
#print axioms Gromov.CurvedNonlinear.ShiftGrowth.tower_estimate
#print axioms Gromov.CurvedNonlinear.ShiftGrowth.induced_estimate
#print axioms Gromov.CurvedNonlinear.curvedRemainder_bound
#print axioms Gromov.CurvedNonlinear.curved_step_bound
#print axioms Gromov.CurvedNonlinear.SharpClock.exists_exact_seed
#print axioms Gromov.CurvedNonlinear.SharpClock.exists_large

/-! ### 2. Curved Nash-Moser localized machine & sharpened derivative loss -/
#print axioms Gromov.CurvedNonlinear.CurvedMachine.high_explicit
#print axioms Gromov.CurvedNonlinear.CurvedSetup.improvement
#print axioms Gromov.CurvedNonlinear.CurvedSetup.run_quantitative
#print axioms Gromov.CurvedNonlinear.CurvedRun.rapid
#print axioms Gromov.CurvedNonlinear.CurvedRun.majorant
#print axioms Gromov.CurvedNonlinear.CurvedRun.limit_smooth
#print axioms Gromov.CurvedNonlinear.CurvedRun.exact
#print axioms Gromov.CurvedNonlinear.sharp_compact_inversion
#print axioms Gromov.CurvedNonlinear.curved_localized
#print axioms Gromov.CurvedNonlinear.flat_localized_sharp

/-! ### 3. Quantitative inversion near singular configurations (`plan/notes/pde.md`) -/
#print axioms Gromov.CurvedNonlinear.sharpLoss_lt_nashLoss
#print axioms Gromov.CurvedNonlinear.sharpLoss_asymptotic
#print axioms Gromov.CurvedNonlinear.sharpLoss_le_linear
#print axioms Gromov.CurvedNonlinear.PoleControl.inv_comp
#print axioms Gromov.CurvedNonlinear.expr_pole_bound
#print axioms Gromov.CurvedNonlinear.recipe_pole_bound
#print axioms Gromov.CurvedNonlinear.recipe_opNorm_bound
#print axioms Gromov.CurvedNonlinear.linearized_correction_cost
#print axioms Gromov.CurvedNonlinear.safe_jet_radius
#print axioms Gromov.CurvedNonlinear.quantitative_curved_inversion
#print axioms Gromov.CurvedNonlinear.quantitative_plan_inversion

/-! ### 4. Global curved smooth local openness & parametric short homotopy lifting -/
#print axioms Gromov.CurvedNonlinear.pullback_smooth
#print axioms Gromov.CurvedNonlinear.curved_one_patch
#print axioms Gromov.CurvedNonlinear.curved_rounds
#print axioms Gromov.CurvedNonlinear.curved_locally_open
#print axioms Gromov.CurvedNonlinear.CurvedBatch.rapid
#print axioms Gromov.CurvedNonlinear.CurvedBatch.majorant
#print axioms Gromov.CurvedNonlinear.CurvedBatch.limit
#print axioms Gromov.CurvedNonlinear.curved_local_inverse
#print axioms Gromov.CurvedNonlinear.localClass_open
#print axioms Gromov.CurvedNonlinear.localClass_inverts
#print axioms Gromov.CurvedNonlinear.curved_single_box_repair
#print axioms Gromov.CurvedNonlinear.curved_box_step
#print axioms Gromov.CurvedNonlinear.curved_carried_all
#print axioms Gromov.CurvedNonlinear.curved_lifts_localClass
#print axioms Gromov.CurvedNonlinear.curved_open_and_lifts_of_generic_inverts
#print axioms Gromov.CurvedNonlinear.curved_lifts_compact

/-! ### 5. All proved Gromov 42 cases upgraded to curved nonlinear openness & lifting -/
#print axioms Gromov.CurvedNonlinear.case42_nonlinear
#print axioms Gromov.CurvedNonlinear.case42_nonlinear_compact
#print axioms Gromov.CurvedNonlinear.curved_nonlinear_n_le_9
#print axioms Gromov.CurvedNonlinear.curved_nonlinear_nine_forty_six
#print axioms Gromov.CurvedNonlinear.curved_nonlinear_reorder
#print axioms Gromov.CurvedNonlinear.curved_nonlinear_fifteen_123
#print axioms Gromov.CurvedNonlinear.curved_nonlinear_nineteen_194
#print axioms Gromov.CurvedNonlinear.curved_nonlinear_twenty_three_281
#print axioms Gromov.CurvedNonlinear.curved_nonlinear_through_two
#print axioms Gromov.CurvedNonlinear.curved_nonlinear_free
#print axioms Gromov.CurvedNonlinear.curved_nonlinear_finiteAlgebra
#print axioms Gromov.CurvedNonlinear.curved_nonlinear_finiteMetric
#print axioms Gromov.CurvedNonlinear.curved_nonlinear_periodic
#print axioms Gromov.CurvedNonlinear.curved_nonlinear_ten_fifty_six_periodic
#print axioms Gromov.CurvedNonlinear.curved_nonlinear_compact_local_finiteAlgebra
#print axioms Gromov.CurvedNonlinear.curved_nonlinear_compact_local_finiteMetric
#print axioms Gromov.CurvedNonlinear.curved_nonlinear_manifold_chart_open
#print axioms Gromov.CurvedNonlinear.curved_nonlinear_manifold_regular_region_dense

/-! ### 6. Flattening-surviving universal adjoint syzygies & cubic obstruction (`SyzygyFlat`) -/
#print axioms Gromov.CurvedNonlinear.SyzygyFlat.symbolAt_zeroPrime_of_minor
#print axioms Gromov.CurvedNonlinear.SyzygyFlat.symbolAt_zeroPrime_of_eval_minor
#print axioms Gromov.CurvedNonlinear.SyzygyFlat.symbolAt_zeroPrime_of_ge_slots_add_n
#print axioms Gromov.CurvedNonlinear.SyzygyFlat.flat_lift_of_ge_slots_add_n
#print axioms Gromov.CurvedNonlinear.SyzygyFlat.no_persistent_of_ge_slots_add_n
#print axioms Gromov.CurvedNonlinear.SyzygyFlat.V24_mul_M24_eq_two
#print axioms Gromov.CurvedNonlinear.SyzygyFlat.symbolAt_zeroPrime_two_four
#print axioms Gromov.CurvedNonlinear.SyzygyFlat.flat_lift_two_four
#print axioms Gromov.CurvedNonlinear.SyzygyFlat.no_persistent_two_four
#print axioms Gromov.CurvedNonlinear.SyzygyFlat.cubic_flat_adjoint_injective

/-! ### 7. Gromov 42 at `10 → 56` (`loss = 4` prescribing, coupled brackets, `Layer` annihilation) -/
#print axioms Gromov.CurvedNonlinear.TenFiftySix.five4
#print axioms Gromov.CurvedNonlinear.TenFiftySix.steer4
#print axioms Gromov.CurvedNonlinear.TenFiftySix.raw_data4
#print axioms Gromov.CurvedNonlinear.TenFiftySix.single_independent4
#print axioms Gromov.CurvedNonlinear.TenFiftySix.member_room4
#print axioms Gromov.CurvedNonlinear.TenFiftySix.have_dyad4
#print axioms Gromov.CurvedNonlinear.TenFiftySix.image_eq4
#print axioms Gromov.CurvedNonlinear.TenFiftySix.prescribe4
#print axioms Gromov.CurvedNonlinear.TenFiftySix.Five.lift
#print axioms Gromov.CurvedNonlinear.TenFiftySix.Free5.simple
#print axioms Gromov.CurvedNonlinear.TenFiftySix.Free5.diverge
#print axioms Gromov.CurvedNonlinear.TenFiftySix.Free5.not_onto
#print axioms Gromov.CurvedNonlinear.TenFiftySix.Free5.planar_of_identity
#print axioms Gromov.CurvedNonlinear.TenFiftySix.ten_fifty_six_moving_planar
#print axioms Gromov.CurvedNonlinear.TenFiftySix.Five.joint
#print axioms Gromov.CurvedNonlinear.TenFiftySix.affineRowTable_eq
#print axioms Gromov.CurvedNonlinear.TenFiftySix.endpointRowTable_eq
#print axioms Gromov.CurvedNonlinear.TenFiftySix.affineCert_ok
#print axioms Gromov.CurvedNonlinear.TenFiftySix.endpointCert_ok
#print axioms Gromov.CurvedNonlinear.TenFiftySix.affine_blind_zero
#print axioms Gromov.CurvedNonlinear.TenFiftySix.endpoint_blind_zero
#print axioms Gromov.CurvedNonlinear.TenFiftySix.pencil_blind_zero
#print axioms Gromov.CurvedNonlinear.TenFiftySix.DrivenLine.visible
#print axioms Gromov.CurvedNonlinear.TenFiftySix.matched_line
#print axioms Gromov.CurvedNonlinear.TenFiftySix.direction_line
#print axioms Gromov.CurvedNonlinear.TenFiftySix.layer_killed_loss4
#print axioms Gromov.CurvedNonlinear.TenFiftySix.no_symplectic_isotropic_residual4

/-! ### 8. Full unconditional proof of Gromov Item 42 at `10 → 56` -/
#print axioms Gromov.CurvedNonlinear.PersistentTenFiftySix.no_residualPoint4
#print axioms Gromov.CurvedNonlinear.PersistentTenFiftySix.no_persistent_ten_fifty_six
#print axioms Gromov.CurvedNonlinear.PersistentTenFiftySix.dilation_lift_ten_fifty_six
#print axioms Gromov.CurvedNonlinear.MovingM1.no_moving_ten_fifty_six
#print axioms Gromov.CurvedNonlinear.MovingM2Cert.hidden_B1b_zero
#print axioms Gromov.CurvedNonlinear.MovingM2Cert.hidden_B2b_zero
#print axioms Gromov.CurvedNonlinear.MovingM2Cert.hidden_Brk2_zero
#print axioms Gromov.CurvedNonlinear.MovingM2Cert.QA_or_QB_ne_zero
#print axioms Gromov.CurvedNonlinear.MovingM2Cert.hidden_BlamA_zero
#print axioms Gromov.CurvedNonlinear.MovingM2Cert.hidden_BlamB_zero
#print axioms Gromov.CurvedNonlinear.MovingM2R3.Hidden_conj
#print axioms Gromov.CurvedNonlinear.MovingM2R3.fixedB_pole_limit
#print axioms Gromov.CurvedNonlinear.MovingM2R3.R3Ex_conj
#print axioms Gromov.CurvedNonlinear.MovingM2R3.stationary_witness_R3
#print axioms Gromov.CurvedNonlinear.MovingM2R3.hidden_B4c_R3_zero
#print axioms Gromov.CurvedNonlinear.MovingM2R3.B4c_covariant_zero
#print axioms Gromov.CurvedNonlinear.MovingM2.no_stationary_ten_fifty_six
#print axioms Gromov.CurvedNonlinear.MovingTenFiftySix.no_direction4
#print axioms Gromov.CurvedNonlinear.MovingTenFiftySix.exclude4
#print axioms Gromov.CurvedNonlinear.MovingTenFiftySix.no_displacement_loss4
#print axioms Gromov.CurvedNonlinear.MovingTenFiftySix.no_displacement_ten_fifty_six
#print axioms Gromov.CurvedNonlinear.MovingTenFiftySix.persistent_only_loss4
#print axioms Gromov.CurvedNonlinear.MovingTenFiftySix.ten_fifty_six_persistent_only
#print axioms Gromov.CurvedNonlinear.ten_fifty_six
#print axioms Gromov.CurvedNonlinear.curved_nonlinear_ten_fifty_six
#print axioms Gromov.CurvedNonlinear.curved_nonlinear_ten_fifty_six_compact
#print axioms Gromov.CurvedNonlinear.dilation_lift_ten_fifty_six
