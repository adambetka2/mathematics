import Gromov.Physics.Curvature
set_option autoImplicit false
noncomputable section

open Gromov.Physics.Curvature
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Shrinking Gromov.Physics.Dilation Einstein.Augmented Gromov.Nash
open scoped Topology
open Gromov.Targets
open Filter

example :
    ∃ δ A : ℝ, 0 < δ ∧ 0 < A ∧ ∀ x : X, ‖x‖ < δ →
      Known x (actual x) ∧ ∀ y : X, ‖y‖ < δ →
        ‖actual x - actual y - tensor (x-y)‖ ≤ A * max ‖x‖ ‖y‖ * ‖x-y‖ := by
  obtain ⟨δ,A,h⟩ := valid
  refine ⟨δ,A,h.pos,h.coeff,fun x hx => ⟨h.known hx,fun y hy => ?_⟩⟩
  have he : actual x - actual y - tensor (x-y) = rest x - rest y := by
    rw [actual,actual,map_sub]
    abel
  rw [he]
  exact h.bound hx hy

example {x : X} {y : L2B ℝ} (h : Known x y) (v : ℕ → Test × Test)
    (hv : Tendsto (fun n => (embedH02 (v n).1,embedH01 (v n).2)) atTop (𝓝 x)) :
    ∃ z : ℕ → L2B ℝ, Tendsto z atTop (𝓝 y) ∧ ∀ᶠ n in atTop,
      (∀ a ∈ ball, IsMetricAt (flatMetric + field (v n).1) a) ∧
      (z n : Vec 3 → ℝ) =ᵐ[μB]
        (fun a => Gromov.Physics.riemann (flatMetric + field (v n).1) a 0 1 0 1) :=
  h v hv
