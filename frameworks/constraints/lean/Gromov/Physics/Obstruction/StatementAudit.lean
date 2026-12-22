import Gromov.Physics.Obstruction

set_option autoImplicit false
noncomputable section

open Gromov.Physics Gromov.Physics.Einstein Gromov.Physics.Einstein.FlatCorrection
open Gromov.Physics.Shrinking Gromov.Physics.Obstruction

example : ∃ f : L2B ℝ × L2B EuclVec, ‖f‖ = 1 ∧
    (∃ j : CcInfB EuclVec, f = (0, embedL2B j) ∧ tsupport j.1 ⊆ closedBallE (1/2)) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ 1/2 →
      ∀ v : H02 Sym2Tensor × H01 Sym2Tensor, L t r v = f → c ≤ r^3*(|t|+r)*‖v‖) ∧
    (∃ δ c C : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ 0 < c ∧ 0 < C ∧
      ∀ t r : ℝ, |t| ≤ r → 0 < r → r ≤ δ →
      (∃ R : Y →L[ℝ] X, (∀ y, L t r (R y) = y) ∧ ∀ y, r^4*‖R y‖ ≤ C*‖y‖) ∧
      ∀ v, L t r v = f → c ≤ r^4 * ‖v‖) :=
  ⟨forcing, forcing_unit, forcing_smooth, lower, central⟩
