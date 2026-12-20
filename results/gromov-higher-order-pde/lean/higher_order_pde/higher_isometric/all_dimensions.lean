module

public import higher_order_pde.higher_isometric.all_dimensions.statement
public import higher_order_pde.higher_isometric.all_dimensions.frame
public import higher_order_pde.higher_isometric.all_dimensions.descent
public import higher_order_pde.higher_isometric.all_dimensions.avoid
public import higher_order_pde.higher_isometric.all_dimensions.theorem_result

@[expose] public section

/-!
Entry point `HigherOrderPDE.HigherIsometric.AllDimensions` for all-points global strong Whitney
openness of the Gromov 73–74 (`l = 2`) higher isometric immersion operator
`Ψ₂(f) = (g(f), K⁺(f))`.

Main exported theorems (all proved with only `[propext, Classical.choice, Quot.sound]`):
- `HigherOrderPDE.HigherIsometric.AllDimensions.allPointsOpen_two_nine : AllPointsOpen29`
- `HigherOrderPDE.HigherIsometric.AllDimensions.allPointsOpen_above : AllPointsOpenAbove`
- `HigherOrderPDE.HigherIsometric.AllDimensions.hasRegularCover_two_nine : HasRegularCover 2 9`
- `HigherOrderPDE.HigherIsometric.AllDimensions.hasRegularCover_above`
- `HigherOrderPDE.HigherIsometric.AllDimensions.idealAvoids_two_nine : IdealAvoids 2 9`
- `HigherOrderPDE.HigherIsometric.AllDimensions.idealAvoids_above`
- `HigherOrderPDE.HigherIsometric.AllDimensions.psi2_descent_impossible`
-/

end
