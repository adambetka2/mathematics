module

public import Gromov.Physics.Modes.Range
public import Gromov.Physics.Transition.Upper

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Modes
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Shrinking Gromov.Physics.Dilation Curvature
open scoped Topology
open Filter

theorem linear :
    ∃ η D : ℝ, 0 < η ∧ 0 < D ∧ ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ η →
    ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      (A : X →L[ℝ] F), ∃ U : Submodule ℝ Out, IsClosed (U : Set Out) ∧
        ¬FiniteDimensional ℝ U ∧ ∃ B : U →L[ℝ] X, ∀ u,
          L t r (B u) = 0 ∧ A (B u) = 0 ∧ tensor (B u) = u.val ∧ ‖B u‖ ≤ D*‖u‖ := by
  obtain ⟨η,_,hη,_,_,H⟩ := Transition.upper
  obtain ⟨θ,hθ,h⟩ := bounded_below
  refine ⟨η,θ⁻¹,hη,by positivity,fun t r ht hr hr' F _ _ _ A => ?_⟩
  obtain ⟨R,hR,_⟩ := H t r ht hr hr'
  obtain ⟨S,hc,hi,hb⟩ := h t r R hR F A
  obtain ⟨U,hu,hj,B,hB⟩ := closed_range (T := tensor) hθ hc hi (fun x hx => (hb x hx).2.2)
  exact ⟨U,hu,hj,B,fun u => ⟨(hb _ (hB u).1).1,(hb _ (hB u).1).2.1,(hB u).2⟩⟩

end Gromov.Physics.Modes
