import Gromov.Physics.NonlinearCost

set_option autoImplicit false
noncomputable section

open Gromov.Physics.NonlinearCost
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Shrinking WeakConstraint

example :
    ∃ B K η : ℝ, 0 < B ∧ 0 < K ∧ 0 < η ∧
    ∀ t r s : ℝ, |t| ≤ 1 → 0 < r → r ≤ η → 0 < s →
    ∀ f : Y, B*s*(‖f‖+‖CostLaw.Q t r f‖) ≤ r^3*(|t|+r) →
      (∃ x, Solves t r s x f ∧ ‖x‖ ≤ K*(‖f‖+‖CostLaw.Q t r f‖)) ∧
      ∀ x, Solves t r s x f → ‖f‖+‖CostLaw.Q t r f‖ ≤ K*‖x‖ := measured

example :
    ∃ B K η : ℝ, 0 < B ∧ 0 < K ∧ 0 < η ∧
    ∀ r : ℝ, 0 < r → r ≤ η → ∀ (f : Y) (M : ℝ), B*Real.sqrt r*M ≤ r^4 →
      (Possible f M r 0 ∧ Possible f M r 1 ∧ Possible f M r (Real.sqrt r)) →
        ∀ t : ℝ, |t| ≤ 1 → ∃ x, Solves t r (Real.sqrt r) x f ∧ ‖x‖ ≤ K*M := three_small

example :
    ∃ f g h : Y, CostLaw.SmoothSource f ∧ CostLaw.SmoothSource g ∧ CostLaw.SmoothSource h ∧
      ∀ K : ℝ, 0 < K → ∃ η : ℝ, 0 < η ∧
      ∀ r : ℝ, 0 < r → r ≤ η → ∀ u v : ℝ, |u| ≤ 1 → |v| ≤ 1 →
        Fails K r u v f ∨ Fails K r u v g ∨ Fails K r u v h := no_two

example (a : ℝ) (ha : 0 ≤ a) :
    ∃ S : Submodule ℝ Y, (∀ f, f ∈ S ↔
      ∃ D δ : ℝ, 0 < D ∧ 0 < δ ∧
        ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ δ →
          ∃ x : X, Solves t r (Real.sqrt r) x (r^8 • f) ∧ r^a * ‖x‖ ≤ D * r^8) ∧
      Module.finrank ℝ (Y ⧸ S) = (![26,24,16,15,10,8,2,2,0] : Fin 9 → ℕ)
        ⟨min 8 ⌊2*a⌋₊,by omega⟩ := codimension ha
