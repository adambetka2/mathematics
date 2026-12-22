import Gromov.Physics.Observation
set_option autoImplicit false
noncomputable section

open Gromov.Physics Einstein Einstein.FlatCorrection Shrinking WeakConstraint Curvature Prescribe
open MeasureTheory

example :
    ∃ K c η : ℝ, 1 ≤ K ∧ 0 < c ∧ 0 < η ∧
    ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ η →
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ c*r^3*(|t|+r) →
    ∀ m : ℕ, ∀ g : ((H02 Sym2Tensor × H01 Sym2Tensor) × Lp ℝ 2 (volume.restrict unitBall)) →
      Fin m → ℝ, Continuous g →
      ∃ x y : X, Solves t r 1 x 0 ∧ Solves t r 1 y 0 ∧
        Known x (actual x) ∧ Known y (actual y) ∧ ‖x‖ ≤ K*ρ ∧ ‖y‖ ≤ K*ρ ∧
        g (x,actual x) = g (y,actual y) ∧
        2*ρ ≤ K*‖x-y‖ ∧ 2*ρ ≤ ‖actual x - actual y‖ := Observation.vacuum

open Observation

example {U : Submodule ℝ Out} {t r s c K ε ρ : ℝ} {σ : Y × U → X}
    {f : Y} {w : U} (h : Slice t r s c K ε ρ σ f w)
    (hi : ¬FiniteDimensional ℝ U) (m : ℕ) (M : ℝ) :
    (∃ (g : X × Out → Fin m → ℝ) (decode : (Fin m → ℝ) → U),
      Continuous g ∧ ∀ u : U, ‖u‖ ≤ ρ →
        ‖(w+u) - decode (g (σ (f,w+u),s⁻¹ • actual (s • σ (f,w+u))))‖ ≤ M) ↔ ρ ≤ M :=
  h.minimax hi (Fin m → ℝ) M
