module

public import Gromov.Physics.Observation.Blind

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Observation
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Shrinking Gromov.Physics.Dilation Curvature
open scoped Topology
open Filter
open Freedom WeakConstraint CostLaw
open scoped NNReal
open Prescribe

theorem vacuum :
    ∃ K c η : ℝ, 1 ≤ K ∧ 0 < c ∧ 0 < η ∧
    ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ η →
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ c*r^3*(|t|+r) →
    ∀ m : ℕ, ∀ g : (X × Out) → Fin m → ℝ, Continuous g →
      ∃ x y : X, Solves t r 1 x 0 ∧ Solves t r 1 y 0 ∧
        Known x (actual x) ∧ Known y (actual y) ∧ ‖x‖ ≤ K*ρ ∧ ‖y‖ ≤ K*ρ ∧
        g (x,actual x) = g (y,actual y) ∧
        2*ρ ≤ K*‖x-y‖ ∧ 2*ρ ≤ ‖actual x - actual y‖ := by
  obtain ⟨K,c,η,hK,hc,hη,h⟩ := indistinguishable
  refine ⟨K,c,η,hK,hc,hη,fun t r ht hr hr' ρ hρ he m g hg => ?_⟩
  have hh := h t r 1 ht hr hr' one_pos 0 ρ hρ (by simpa [mul_assoc c] using he) (Fin m → ℝ) g hg
  simpa only [one_smul,curvature,inv_one,profile,map_zero,norm_zero,zero_add] using hh

end Gromov.Physics.Observation
