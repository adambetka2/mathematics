import higher_order_pde.higher_isometric.all_dimensions

/-!
Independent theorem-type and axiom audit for `HigherOrderPDE.HigherIsometric.AllDimensions`.
Prints exact types and `#print axioms` for every main root theorem; allowed axioms are
exclusively subsets of `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

#check @HigherOrderPDE.HigherIsometric.AllDimensions.allPointsOpen_two_nine
#check @HigherOrderPDE.HigherIsometric.AllDimensions.allPointsOpen_above
#check @HigherOrderPDE.HigherIsometric.AllDimensions.hasRegularCover_two_nine
#check @HigherOrderPDE.HigherIsometric.AllDimensions.hasRegularCover_above
#check @HigherOrderPDE.HigherIsometric.AllDimensions.idealAvoids_two_nine
#check @HigherOrderPDE.HigherIsometric.AllDimensions.idealAvoids_above
#check @HigherOrderPDE.HigherIsometric.AllDimensions.psi2_exclusion
#check @HigherOrderPDE.HigherIsometric.AllDimensions.psi2_descent_impossible

#print axioms HigherOrderPDE.HigherIsometric.AllDimensions.allPointsOpen_two_nine
#print axioms HigherOrderPDE.HigherIsometric.AllDimensions.allPointsOpen_above
#print axioms HigherOrderPDE.HigherIsometric.AllDimensions.hasRegularCover_two_nine
#print axioms HigherOrderPDE.HigherIsometric.AllDimensions.hasRegularCover_above
#print axioms HigherOrderPDE.HigherIsometric.AllDimensions.idealAvoids_two_nine
#print axioms HigherOrderPDE.HigherIsometric.AllDimensions.idealAvoids_above
#print axioms HigherOrderPDE.HigherIsometric.AllDimensions.psi2_exclusion
#print axioms HigherOrderPDE.HigherIsometric.AllDimensions.psi2_descent_impossible
