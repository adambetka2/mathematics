import gromov.curved_nonlinear.next42

/-!
# Full Theorem-Type and Axiom Audit for `Gromov.CurvedNonlinear.Next42`

Prints both the exact type (`#check`) and the exact axiom dependencies (`#print axioms`)
for every main theorem root in `Gromov.CurvedNonlinear.Next42`.
Every `#print axioms` must report only subsets of `[propext, Classical.choice, Quot.sound]`.
-/

/-! ### 1. Core Definitions -/
#print Gromov.CurvedNonlinear.Next42.loss4BoundaryN
#print Gromov.CurvedNonlinear.Next42.loss4BoundaryQ
#print Gromov.CurvedNonlinear.Next42.InLoss4Region
#print Gromov.CurvedNonlinear.Next42.InReorder4r4Region
#print Gromov.CurvedNonlinear.Next42.InReorder4r4Loss6Region
#print Gromov.CurvedNonlinear.Next42.Remaining42Condition
#print Gromov.CurvedNonlinear.Next42.Hidden4

/-! ### 2. Symbol Kernel Dimension Bound and Persistence Reduction (`Loss4Boundary`) -/
#check @Gromov.CurvedNonlinear.Next42.cost_forces_nullity_le_two
#print axioms Gromov.CurvedNonlinear.Next42.cost_forces_nullity_le_two

#check @Gromov.CurvedNonlinear.Next42.loss4_nullity_eq_two
#print axioms Gromov.CurvedNonlinear.Next42.loss4_nullity_eq_two

#check @Gromov.CurvedNonlinear.Next42.loss4_persistent_only
#print axioms Gromov.CurvedNonlinear.Next42.loss4_persistent_only

#check @Gromov.CurvedNonlinear.Next42.twelve_eighty_persistent_only
#print axioms Gromov.CurvedNonlinear.Next42.twelve_eighty_persistent_only

#check @Gromov.CurvedNonlinear.Next42.loss4_boundary_persistent_only
#print axioms Gromov.CurvedNonlinear.Next42.loss4_boundary_persistent_only

/-! ### 3. Loss-Four Boundary, Full Loss-Four Region, and `12 → 80` (`Loss4Boundary`) -/
#check @Gromov.CurvedNonlinear.Next42.no_persistent_loss4
#print axioms Gromov.CurvedNonlinear.Next42.no_persistent_loss4

#check @Gromov.CurvedNonlinear.Next42.dilation_lift_loss4
#print axioms Gromov.CurvedNonlinear.Next42.dilation_lift_loss4

#check @Gromov.CurvedNonlinear.Next42.case42_loss4
#print axioms Gromov.CurvedNonlinear.Next42.case42_loss4

#check @Gromov.CurvedNonlinear.Next42.nonlinear_case42_loss4
#print axioms Gromov.CurvedNonlinear.Next42.nonlinear_case42_loss4

#check @Gromov.CurvedNonlinear.Next42.nonlinear_case42_loss4_compact
#print axioms Gromov.CurvedNonlinear.Next42.nonlinear_case42_loss4_compact

#check @Gromov.CurvedNonlinear.Next42.no_persistent_12_80
#print axioms Gromov.CurvedNonlinear.Next42.no_persistent_12_80

#check @Gromov.CurvedNonlinear.Next42.dilation_lift_12_80
#print axioms Gromov.CurvedNonlinear.Next42.dilation_lift_12_80

#check @Gromov.CurvedNonlinear.Next42.case42_12_80
#print axioms Gromov.CurvedNonlinear.Next42.case42_12_80

#check @Gromov.CurvedNonlinear.Next42.nonlinear_case42_12_80
#print axioms Gromov.CurvedNonlinear.Next42.nonlinear_case42_12_80

#check @Gromov.CurvedNonlinear.Next42.nonlinear_case42_12_80_compact
#print axioms Gromov.CurvedNonlinear.Next42.nonlinear_case42_12_80_compact

#check @Gromov.CurvedNonlinear.Next42.no_persistent_loss4_boundary
#print axioms Gromov.CurvedNonlinear.Next42.no_persistent_loss4_boundary

#check @Gromov.CurvedNonlinear.Next42.dilation_lift_loss4_boundary
#print axioms Gromov.CurvedNonlinear.Next42.dilation_lift_loss4_boundary

#check @Gromov.CurvedNonlinear.Next42.case42_loss4_boundary
#print axioms Gromov.CurvedNonlinear.Next42.case42_loss4_boundary

#check @Gromov.CurvedNonlinear.Next42.nonlinear_case42_loss4_boundary
#print axioms Gromov.CurvedNonlinear.Next42.nonlinear_case42_loss4_boundary

/-! ### 4. Independent Pure Third-Order `Reorder` Persistence Exclusion (`ReorderPersistent`) -/
#check @Gromov.CurvedNonlinear.Next42.can_move_budget
#print axioms Gromov.CurvedNonlinear.Next42.can_move_budget

#check @Gromov.CurvedNonlinear.Next42.no_persistent_reorder_4r4
#print axioms Gromov.CurvedNonlinear.Next42.no_persistent_reorder_4r4

#check @Gromov.CurvedNonlinear.Next42.dilation_lift_reorder_4r4
#print axioms Gromov.CurvedNonlinear.Next42.dilation_lift_reorder_4r4

#check @Gromov.CurvedNonlinear.Next42.no_persistent_12_80_reorder
#print axioms Gromov.CurvedNonlinear.Next42.no_persistent_12_80_reorder

#check @Gromov.CurvedNonlinear.Next42.no_persistent_16_139
#print axioms Gromov.CurvedNonlinear.Next42.no_persistent_16_139

#check @Gromov.CurvedNonlinear.Next42.dilation_lift_16_139
#print axioms Gromov.CurvedNonlinear.Next42.dilation_lift_16_139

#check @Gromov.CurvedNonlinear.Next42.no_persistent_20_214
#print axioms Gromov.CurvedNonlinear.Next42.no_persistent_20_214

#check @Gromov.CurvedNonlinear.Next42.dilation_lift_20_214
#print axioms Gromov.CurvedNonlinear.Next42.dilation_lift_20_214

/-! ### 5. Depth-4 Packed Certificate & Beyond Loss-4 (`16 → 139`, `InReorder4r4Loss6Region`) -/
#check @Gromov.CurvedNonlinear.Next42.Hidden4Cert.stationary_witness4
#print axioms Gromov.CurvedNonlinear.Next42.Hidden4Cert.stationary_witness4

#check @Gromov.CurvedNonlinear.Next42.Hidden4Cert.hidden4_B1b_Cs5_zero
#print axioms Gromov.CurvedNonlinear.Next42.Hidden4Cert.hidden4_B1b_Cs5_zero

#check @Gromov.CurvedNonlinear.Next42.algIndep_of_first_steer
#print axioms Gromov.CurvedNonlinear.Next42.algIndep_of_first_steer

#check @Gromov.CurvedNonlinear.Next42.contradiction_of_algIndep_and_steer5
#print axioms Gromov.CurvedNonlinear.Next42.contradiction_of_algIndep_and_steer5

#check @Gromov.CurvedNonlinear.Next42.exclude_of_quot2_and_ker4
#print axioms Gromov.CurvedNonlinear.Next42.exclude_of_quot2_and_ker4

#check @Gromov.CurvedNonlinear.Next42.no_displacement_4r4_loss6
#print axioms Gromov.CurvedNonlinear.Next42.no_displacement_4r4_loss6

#check @Gromov.CurvedNonlinear.Next42.case42_4r4_loss6
#print axioms Gromov.CurvedNonlinear.Next42.case42_4r4_loss6

#check @Gromov.CurvedNonlinear.Next42.nonlinear_case42_4r4_loss6
#print axioms Gromov.CurvedNonlinear.Next42.nonlinear_case42_4r4_loss6

#check @Gromov.CurvedNonlinear.Next42.case42_16_139
#print axioms Gromov.CurvedNonlinear.Next42.case42_16_139

#check @Gromov.CurvedNonlinear.Next42.nonlinear_case42_16_139
#print axioms Gromov.CurvedNonlinear.Next42.nonlinear_case42_16_139

#check @Gromov.CurvedNonlinear.Next42.nonlinear_case42_16_139_compact
#print axioms Gromov.CurvedNonlinear.Next42.nonlinear_case42_16_139_compact

/-! ### 6. Updated Reduction of `Conjecture42` -/
#check @Gromov.CurvedNonlinear.Next42.reduced42_next
#print axioms Gromov.CurvedNonlinear.Next42.reduced42_next
