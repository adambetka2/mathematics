import higher_order_pde.higher_isometric.all_points

/-! Comprehensive type and axiom audit for `HigherOrderPDE.HigherIsometric.AllPoints`.

Every main root theorem below has its exact type printed via `#check` and its axiom dependencies
printed via `#print axioms`. Only subsets of `[propext, Classical.choice, Quot.sound]` are allowed,
and every listed root is replayed through `leanexport` + `lake check --from-export ... --paranoid`. -/

-- Main All-Points Openness & Regular Cover Roots (n = 2, q = 9 and all q > qThreshold 2 = 8)
#check @HigherOrderPDE.HigherIsometric.AllPoints.gromov_73_74_all_points_openness_2_9
#check @HigherOrderPDE.HigherIsometric.AllPoints.gromov_73_74_all_points_openness_n2
#check @HigherOrderPDE.HigherIsometric.AllPoints.gromov_73_74_regular_cover_2_9
#check @HigherOrderPDE.HigherIsometric.AllPoints.gromov_73_74_regular_cover_n2
#check @HigherOrderPDE.HigherIsometric.AllPoints.higher_isometric_all_points_openness_2_9
#check @HigherOrderPDE.HigherIsometric.AllPoints.higher_isometric_all_points_openness_n2
#check @HigherOrderPDE.HigherIsometric.AllPoints.psi2_cover_n2
#check @HigherOrderPDE.HigherIsometric.AllPoints.psi2_avoids_n2
#check @HigherOrderPDE.HigherIsometric.AllPoints.psi2_exclusion_n2

-- Complete n = 1, q > qThreshold 1 = 2 (q ≥ 3) Roots
#check @HigherOrderPDE.HigherIsometric.AllPoints.gromov_73_74_all_points_openness_n1
#check @HigherOrderPDE.HigherIsometric.AllPoints.gromov_73_74_regular_cover_n1
#check @HigherOrderPDE.HigherIsometric.AllPoints.higher_isometric_all_points_openness_n1
#check @HigherOrderPDE.HigherIsometric.AllPoints.psi2_cover_n1
#check @HigherOrderPDE.HigherIsometric.AllPoints.psi2_avoids_n1
#check @HigherOrderPDE.HigherIsometric.AllPoints.psi2_exclusion_n1

-- Core Algebraic & Differential Machinery (n = 2 & Universal General-n)
#check @HigherOrderPDE.HigherIsometric.AllPoints.dn_rank39_e0_or_e1
#check @HigherOrderPDE.HigherIsometric.AllPoints.det_dn39_ne_zero_of_deriv
#check @HigherOrderPDE.HigherIsometric.AllPoints.clearsDN_contradiction_of_dn39
#check @HigherOrderPDE.HigherIsometric.AllPoints.independent_twoJet_of_omit
#check @HigherOrderPDE.HigherIsometric.AllPoints.last_active_ge_three
#check @HigherOrderPDE.HigherIsometric.AllPoints.movement_on_component
#check @HigherOrderPDE.HigherIsometric.AllPoints.retarget_and_move_fixing_others
#check @HigherOrderPDE.HigherIsometric.AllPoints.clearsDN_contradiction_of_symbol
#check @HigherOrderPDE.HigherIsometric.AllPoints.allPointsOpenness2_of_dn_symbol_step
#check @HigherOrderPDE.HigherIsometric.AllPoints.allPointsOpenness2_implies_fixed_point

-- Axiom Audits (all must be subsets of [propext, Classical.choice, Quot.sound])
#print axioms HigherOrderPDE.HigherIsometric.AllPoints.gromov_73_74_all_points_openness_2_9
#print axioms HigherOrderPDE.HigherIsometric.AllPoints.gromov_73_74_all_points_openness_n2
#print axioms HigherOrderPDE.HigherIsometric.AllPoints.gromov_73_74_regular_cover_2_9
#print axioms HigherOrderPDE.HigherIsometric.AllPoints.gromov_73_74_regular_cover_n2
#print axioms HigherOrderPDE.HigherIsometric.AllPoints.higher_isometric_all_points_openness_2_9
#print axioms HigherOrderPDE.HigherIsometric.AllPoints.higher_isometric_all_points_openness_n2
#print axioms HigherOrderPDE.HigherIsometric.AllPoints.psi2_cover_n2
#print axioms HigherOrderPDE.HigherIsometric.AllPoints.psi2_avoids_n2
#print axioms HigherOrderPDE.HigherIsometric.AllPoints.psi2_exclusion_n2
#print axioms HigherOrderPDE.HigherIsometric.AllPoints.gromov_73_74_all_points_openness_n1
#print axioms HigherOrderPDE.HigherIsometric.AllPoints.gromov_73_74_regular_cover_n1
#print axioms HigherOrderPDE.HigherIsometric.AllPoints.higher_isometric_all_points_openness_n1
#print axioms HigherOrderPDE.HigherIsometric.AllPoints.psi2_cover_n1
#print axioms HigherOrderPDE.HigherIsometric.AllPoints.psi2_avoids_n1
#print axioms HigherOrderPDE.HigherIsometric.AllPoints.psi2_exclusion_n1
#print axioms HigherOrderPDE.HigherIsometric.AllPoints.dn_rank39_e0_or_e1
#print axioms HigherOrderPDE.HigherIsometric.AllPoints.det_dn39_ne_zero_of_deriv
#print axioms HigherOrderPDE.HigherIsometric.AllPoints.clearsDN_contradiction_of_dn39
#print axioms HigherOrderPDE.HigherIsometric.AllPoints.independent_twoJet_of_omit
#print axioms HigherOrderPDE.HigherIsometric.AllPoints.last_active_ge_three
#print axioms HigherOrderPDE.HigherIsometric.AllPoints.movement_on_component
#print axioms HigherOrderPDE.HigherIsometric.AllPoints.retarget_and_move_fixing_others
#print axioms HigherOrderPDE.HigherIsometric.AllPoints.clearsDN_contradiction_of_symbol
#print axioms HigherOrderPDE.HigherIsometric.AllPoints.allPointsOpenness2_of_dn_symbol_step
#print axioms HigherOrderPDE.HigherIsometric.AllPoints.allPointsOpenness2_implies_fixed_point
