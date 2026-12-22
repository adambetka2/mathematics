module

public import Gromov.Physics.Transition.Upper
public import Gromov.Physics.Obstruction

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Transition
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology

open Shrinking

theorem sharp :
    ∃ (δ c C : ℝ) (g : Y), 0 < δ ∧ δ ≤ 1/2 ∧ 0 < c ∧ 0 < C ∧ ‖g‖ = 1 ∧
      (∃ j : CcInfB EuclVec, g = (0, embedL2B j) ∧ tsupport j.1 ⊆ closedBallE (1/2)) ∧
      ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ δ →
      (∃ R : Y →L[ℝ] X, (∀ f, L t r (R f) = f) ∧
        (∀ f, r^3*(|t|+r) * ‖R f‖ ≤ C * ‖f‖) ∧
         ∀ f, moments f = 0 → r^2*(|t|+r) * ‖R f‖ ≤ C * ‖f‖) ∧
      ∀ v, L t r v = g → c ≤ r^3 * (|t|+r) * ‖v‖ := by
  obtain ⟨δ,C,hδ,hd,hC,h⟩ := upper
  obtain ⟨c,hc,h'⟩ := Obstruction.lower
  exact ⟨δ,c,C,Obstruction.forcing,hδ,hd,hc,hC,Obstruction.forcing_unit,Obstruction.forcing_smooth,
    fun t r ht hr hrd => ⟨h t r ht hr hrd,h' t r ht hr (hrd.trans hd)⟩⟩

end Gromov.Physics.Transition
