module

public import higher_order_pde.higher_isometric.axis.exclusion

@[expose] public section

/-! One generic set works at every point, in all positive dimensions.
The inverse order and the formula are uniform across this set. -/

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open MvPolynomial Gromov Gromov.Jets Gromov.Universal Gromov.TwoJet
open Gromov.Curved.Poly Gromov.Curved.Descent
open HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.Waring
open HigherOrderPDE.HigherIsometric

namespace HigherOrderPDE.HigherIsometric.Axis

open AllPoints Gromov.Nash Gromov.Targets

variable {n q : ℕ}

theorem avoids (hn : 0 < n) (hq : qThreshold n < q) : AvoidsSmallSetsPsi2 n q :=
  avoids_of_exclusion fun _ _ _ _ p hp _ hb ho => exclusion hn hq p hp hb ho

theorem cover (hn : 0 < n) (hq : qThreshold n < q) :
    ∃ (b : RingX n q) (S : Finset (Index n q)) (G : Finset (RingX n q)),
      S.Nonempty ∧ b ∈ idealPsi2 n q ∧ b ∈ subringOf S ∧ Gromov.Curved.Poly.Cover S G b :=
  hasRegularCoverPsi2_of_avoids (by omega) (avoids hn hq)

theorem all_points (hn : 0 < n) (hq : qThreshold n < q) :
    ∃ (d : ℕ) (M : GenMachine (psi2Op n q) d) (U : Set (R n → R q)),
      StrongGeneric n q U ∧
      ∀ X ∈ U, (∀ x : R n, jet d X x ∈ M.domain) ∧
      ∀ K L : Set (R n), IsCompact K → IsCompact L → K ⊆ interior L →
        UniformCompactOpen (Psi2 (n := n) (q := q)) ValidTarget2 X K L :=
  allPointsOpenness2_of_cover (cover hn hq)

theorem general : AllPoints.Target_general := fun _ _ hn hq => all_points hn hq

theorem three : AllPoints.AllPointsOpenness2 3 22 := all_points (by decide) (by decide)

theorem four : AllPoints.AllPointsOpenness2 4 46 := all_points (by decide) (by decide)

end HigherOrderPDE.HigherIsometric.Axis
