import Gromov.Physics.Sensors

set_option autoImplicit false
noncomputable section
open Gromov.Physics Gromov.Physics.Einstein Gromov.Physics.Einstein.FlatCorrection
open Gromov.Physics.Shrinking Gromov.Physics.Sensors Gromov.Physics.Scaling
open Gromov.Physics.Projected Gromov.Physics.Projected.Channels

example {δ : ℝ} (hd : Healthy δ) (φ : CcInfB ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ δ →
      ∃ U : (Fin 10 → ℝ) →L[ℝ] (H02 Sym2Tensor × H01 Sym2Tensor), ‖U‖ ≤ C ∧
        ∀ z, L t r (U z) = columns t r φ (fun i => r^2 * weights t i * z i) :=
  lift hd φ true

example {δ : ℝ} (hd : Healthy δ) (φ : CcInfB ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ δ →
      ∃ V : (Fin 10 → ℝ) →L[ℝ] (H02 Sym2Tensor × H01 Sym2Tensor), ‖V‖ ≤ C ∧
        ∀ z, L t r (V z) = columns t r φ (fun i => r^3 * z i) := by
  simpa only [factor,Bool.false_eq_true,↓reduceIte,mul_one] using lift hd φ false

example {δ C : ℝ} (φ : CcInfB ℝ) (F : ℝ → ℝ → (L2B ℝ × L2B EuclVec) →L[ℝ] (Fin 10 → ℝ))
    (hd : 0 < δ) (he : ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ δ →
      (∀ z, F t r (columns t r φ z) = r • z) ∧
      ∀ x i, |F t r (L t r x) i| ≤ r^3 * (|weights t i|+r) * (C * ‖x‖)) :
    ∃ ε K, 0 < ε ∧ 1 ≤ K ∧ Bridge.HasTests L F ε K :=
  sufficient φ F hd he
