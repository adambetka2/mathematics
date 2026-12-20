import gromov.curved_nonlinear.eleven

/-!
# Full Theorem-Type and Axiom Audit for `Gromov.CurvedNonlinear.Eleven` (`11 → 67`)

Prints both the exact type (`#check`) and the exact axiom dependencies (`#print axioms`)
for every main theorem root in `Gromov.CurvedNonlinear.Eleven`.
Every `#print axioms` must report only subsets of `[propext, Classical.choice, Quot.sound]`.
-/

/-! ### 1. Core Definitions -/
#print Gromov.CurvedNonlinear.Eleven.loss5BoundaryN
#print Gromov.CurvedNonlinear.Eleven.loss5BoundaryQ
#print Gromov.CurvedNonlinear.Eleven.InLoss5Region
#print Gromov.CurvedNonlinear.Eleven.Hidden21L
#print Gromov.CurvedNonlinear.Eleven.ResidualPoint5
#print Gromov.CurvedNonlinear.Eleven.TorsionWedgeCompat
#print Gromov.CurvedNonlinear.Eleven.ScalarSL2Closure

/-! ### 2. Exact Arithmetic, Kernel Nullity, Split, Prescribing, and Rank Bound (`Prescribe5`) -/
#check @Gromov.CurvedNonlinear.Eleven.loss4_ineq_fails_11_67
#print axioms Gromov.CurvedNonlinear.Eleven.loss4_ineq_fails_11_67

#check @Gromov.CurvedNonlinear.Eleven.loss5_ineq_holds_11_67
#print axioms Gromov.CurvedNonlinear.Eleven.loss5_ineq_holds_11_67

#check @Gromov.CurvedNonlinear.Eleven.nullity_eq_two_of_loss5
#print axioms Gromov.CurvedNonlinear.Eleven.nullity_eq_two_of_loss5

#check @Gromov.CurvedNonlinear.Eleven.nullity_eq_two_11_67
#print axioms Gromov.CurvedNonlinear.Eleven.nullity_eq_two_11_67

#check @Gromov.CurvedNonlinear.Eleven.split_of_loss5
#print axioms Gromov.CurvedNonlinear.Eleven.split_of_loss5

#check @Gromov.CurvedNonlinear.Eleven.split_11_67
#print axioms Gromov.CurvedNonlinear.Eleven.split_11_67

#check @Gromov.CurvedNonlinear.Eleven.prescribe5
#print axioms Gromov.CurvedNonlinear.Eleven.prescribe5

#check @Gromov.CurvedNonlinear.Eleven.rank_vary_ge_of_room
#print axioms Gromov.CurvedNonlinear.Eleven.rank_vary_ge_of_room

#check @Gromov.CurvedNonlinear.Eleven.rank_vary_ge_seven_room5
#print axioms Gromov.CurvedNonlinear.Eleven.rank_vary_ge_seven_room5

#check @Gromov.CurvedNonlinear.Eleven.rank_vary_comb_ge_five
#print axioms Gromov.CurvedNonlinear.Eleven.rank_vary_comb_ge_five

/-! ### 3. Moving-Ratio Exclusion (M1) at `loss = 5` (`MovingM1`) -/
#check @Gromov.CurvedNonlinear.Eleven.no_moving_loss5
#print axioms Gromov.CurvedNonlinear.Eleven.no_moving_loss5

/-! ### 4. 21-Dimensional 4-Operator System `Hidden21L` and Depth-4 Certificates (`Hidden21L`, `MovingM2Cert`) -/
#check @Gromov.CurvedNonlinear.Eleven.Hidden21L.stationary_witness21L
#print axioms Gromov.CurvedNonlinear.Eleven.Hidden21L.stationary_witness21L

#check @Gromov.CurvedNonlinear.Eleven.Hidden21L.hidden21L_I3_H01_zero
#print axioms Gromov.CurvedNonlinear.Eleven.Hidden21L.hidden21L_I3_H01_zero

#check @Gromov.CurvedNonlinear.Eleven.Hidden21L.hidden21L_B4a_par_zero
#print axioms Gromov.CurvedNonlinear.Eleven.Hidden21L.hidden21L_B4a_par_zero

#check @Gromov.CurvedNonlinear.Eleven.Hidden21L.hidden21L_B4a_lam_zero
#print axioms Gromov.CurvedNonlinear.Eleven.Hidden21L.hidden21L_B4a_lam_zero

#check @Gromov.CurvedNonlinear.Eleven.MovingM2Cert.hidden4_B1b_Cs4_zero
#print axioms Gromov.CurvedNonlinear.Eleven.MovingM2Cert.hidden4_B1b_Cs4_zero

#check @Gromov.CurvedNonlinear.Eleven.MovingM2Cert.hidden4_B2b_Cs4_zero
#print axioms Gromov.CurvedNonlinear.Eleven.MovingM2Cert.hidden4_B2b_Cs4_zero

#check @Gromov.CurvedNonlinear.Eleven.MovingM2Cert.hidden4_Brk2_Cs3_zero
#print axioms Gromov.CurvedNonlinear.Eleven.MovingM2Cert.hidden4_Brk2_Cs3_zero

#check @Gromov.CurvedNonlinear.Eleven.MovingM2Cert.hidden4_Blam_Cs4_zero
#print axioms Gromov.CurvedNonlinear.Eleven.MovingM2Cert.hidden4_Blam_Cs4_zero

/-! ### 5. Unconditional Moving-Branch Closure & Persistence Reduction (`MovingM2`, `Eleven`) -/
#check @Gromov.CurvedNonlinear.Eleven.no_stationary_loss5
#print axioms Gromov.CurvedNonlinear.Eleven.no_stationary_loss5

#check @Gromov.CurvedNonlinear.Eleven.no_displacement_loss5
#print axioms Gromov.CurvedNonlinear.Eleven.no_displacement_loss5

#check @Gromov.CurvedNonlinear.Eleven.no_displacement_11_67
#print axioms Gromov.CurvedNonlinear.Eleven.no_displacement_11_67

#check @Gromov.CurvedNonlinear.Eleven.persistent_only_loss5
#print axioms Gromov.CurvedNonlinear.Eleven.persistent_only_loss5

#check @Gromov.CurvedNonlinear.Eleven.persistent_only_loss5_boundary
#print axioms Gromov.CurvedNonlinear.Eleven.persistent_only_loss5_boundary

#check @Gromov.CurvedNonlinear.Eleven.eleven_sixty_seven_persistent_only
#print axioms Gromov.CurvedNonlinear.Eleven.eleven_sixty_seven_persistent_only

#check @Gromov.CurvedNonlinear.Eleven.eleven_sixty_seven_not_dilation_lift
#print axioms Gromov.CurvedNonlinear.Eleven.eleven_sixty_seven_not_dilation_lift

#check @Gromov.CurvedNonlinear.Eleven.case42_11_67_of_dilation_lift
#print axioms Gromov.CurvedNonlinear.Eleven.case42_11_67_of_dilation_lift

#check @Gromov.CurvedNonlinear.Eleven.nonlinear_case42_11_67_of_dilation_lift
#print axioms Gromov.CurvedNonlinear.Eleven.nonlinear_case42_11_67_of_dilation_lift

#check @Gromov.CurvedNonlinear.Eleven.eleven_sixty_seven_reduction
#print axioms Gromov.CurvedNonlinear.Eleven.eleven_sixty_seven_reduction

/-! ### 6. Loss-5 Persistence Exclusions & Concrete Rational Obstruction Witnesses (`PersistenceObstruction`) -/
#check @Gromov.CurvedNonlinear.Eleven.no_rankLe2_residual5
#print axioms Gromov.CurvedNonlinear.Eleven.no_rankLe2_residual5

#check @Gromov.CurvedNonlinear.Eleven.no_scalarSL2_residual5
#print axioms Gromov.CurvedNonlinear.Eleven.no_scalarSL2_residual5

#check @Gromov.CurvedNonlinear.Eleven.compatible_jet_planar4
#print axioms Gromov.CurvedNonlinear.Eleven.compatible_jet_planar4

#check @Gromov.CurvedNonlinear.Eleven.compatible_jet_B4c
#print axioms Gromov.CurvedNonlinear.Eleven.compatible_jet_B4c

#check @Gromov.CurvedNonlinear.Eleven.moving_15dim_obstruction_I3
#print axioms Gromov.CurvedNonlinear.Eleven.moving_15dim_obstruction_I3
