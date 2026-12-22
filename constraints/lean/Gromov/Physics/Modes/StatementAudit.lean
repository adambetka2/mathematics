import Gromov.Physics.Modes

set_option autoImplicit false
noncomputable section

open Gromov.Physics Einstein Einstein.FlatCorrection Shrinking Curvature Modes
open MeasureTheory

example :
    ∃ η D : ℝ, 0 < η ∧ 0 < D ∧ ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ η →
    ∀ m : ℕ, ∀ A : (H02 Sym2Tensor × H01 Sym2Tensor) →L[ℝ] (Fin m → ℝ),
      ∃ U : Submodule ℝ (Lp ℝ 2 (volume.restrict unitBall)),
        IsClosed (U : Set (Lp ℝ 2 (volume.restrict unitBall))) ∧ ¬FiniteDimensional ℝ U ∧
        ∃ B : U →L[ℝ] (H02 Sym2Tensor × H01 Sym2Tensor), ∀ u,
          L t r (B u) = 0 ∧ A (B u) = 0 ∧ tensor (B u) = u.val ∧ ‖B u‖ ≤ D*‖u‖ := by
  obtain ⟨η,D,hη,hD,h⟩ := Modes.linear
  exact ⟨η,D,hη,hD,fun t r ht hr hr' m A => h t r ht hr hr' (Fin m → ℝ) A⟩
