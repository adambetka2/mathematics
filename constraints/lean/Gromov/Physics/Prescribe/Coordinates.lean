module

public import Gromov.Physics.Prescribe.Radius

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Prescribe
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Shrinking Gromov.Physics.Dilation Curvature
open scoped Topology
open Filter
open Freedom WeakConstraint CostLaw
open scoped NNReal

variable {U : Submodule ℝ Out} {P : Out →L[ℝ] U} {t r s C D K ε δ A b : ℝ}
  {S : Y × U →L[ℝ] X} {x y : X}

namespace Patch
variable (h : Patch t r s K δ A b ε P S)
include h

theorem difference (hx : ‖x‖ ≤ radius t r s b) (hy : ‖y‖ ≤ radius t r s b) :
    ‖S (defect t r s P x) - S (defect t r s P y)‖ ≤ K^2*(A*b)*‖x-y‖ := by
  rw [← map_sub]
  apply le_of_mul_le_mul_left _ (d_pos t h.positive)
  exact (h.solver.control h.cost_pos h.positive _).trans
    ((mul_le_mul_of_nonneg_left (h.nonlinear_bound hx hy).1
      (sq_nonneg K)).trans (le_of_eq (by ring)))

theorem chart : Chart S (defect t r s P) (radius t r s b) := by
  refine ⟨h.pos,?_,fun x y hx hy => ?_⟩
  · rw [defect,h.regular.zero.1,h.regular.zero.2,map_zero]; rfl
  · exact (h.difference hx hy).trans ((mul_le_mul_of_nonneg_right h.cut.half
      (norm_nonneg _)).trans (le_of_eq (by ring)))

theorem equation (hx : ‖x‖ ≤ radius t r s b) (p : Y × U) :
    Realizes t r s x p ↔ joint t r P (change S (defect t r s P) x) = p := by
  have he : joint t r P (change S (defect t r s P) x) =
      (scaled t r s x,P (curvature s x)) := by
    rw [maps h.solver.right,split t r h.regular.scale,split_curvature h.regular.scale,map_add]
    rfl
  rw [he,Realizes,h.regular.iff _ (h.inside hx),← h.solver.proj.iff]
  exact ⟨fun ⟨hf,_,hu⟩ => Prod.ext hf hu,fun hp =>
    ⟨congrArg Prod.fst hp,h.regular.known x (h.inside hx),congrArg Prod.snd hp⟩⟩

theorem solve (p : Y × U) (hp : 2*K*price t r p ≤ radius t r s b) :
    ∃! x, ‖x‖ ≤ radius t r s b ∧ change S (defect t r s P) x = S p := by
  apply h.chart.inverse
  exact (mul_le_mul_of_nonneg_left (h.solver.pay p) (by norm_num : (0:ℝ) ≤ 2)).trans
    (by rwa [← mul_assoc])

theorem identifies {p : Y × U} (hx : ‖x‖ ≤ radius t r s b)
    (he : change S (defect t r s P) x = S p) : Realizes t r s x p := by
  apply (h.equation hx p).mpr
  rw [he,h.solver.right]

theorem lower {p q : Y × U} (hx : ‖x‖ ≤ radius t r s b) (hy : ‖y‖ ≤ radius t r s b)
    (he : Realizes t r s x p) (hf : Realizes t r s y q) :
    price t r (p-q) ≤ 2*K*‖x-y‖ := by
  have hu := (h.equation hx p).mp he
  have hv := (h.equation hy q).mp hf
  rw [← hu,← hv,← map_sub]
  have hk := h.cost_pos
  refine (h.solver.force _).trans ((mul_le_mul_of_nonneg_left
    (h.chart.comparison hx hy).2 hk.le).trans ?_)
  nlinarith [mul_nonneg hk.le (norm_nonneg (x-y))]

theorem upper {p q : Y × U} (hx : ‖x‖ ≤ radius t r s b) (hy : ‖y‖ ≤ radius t r s b)
    (he : change S (defect t r s P) x = S p) (hf : change S (defect t r s P) y = S q) :
    ‖x-y‖ ≤ 2*K*price t r (p-q) := by
  have hb := (h.chart.comparison hx hy).1
  rw [he,hf,← map_sub] at hb
  linarith only [hb.trans (h.solver.pay (p-q))]

end Patch

end Gromov.Physics.Prescribe
