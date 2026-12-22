module

public import Gromov.Physics.Prescribe.Coordinates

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

theorem compare_curvature {p q : Y × U}
    (hx : ‖x‖ ≤ radius t r s b) (hy : ‖y‖ ≤ radius t r s b)
    (he : change S (defect t r s P) x = S p) (hf : change S (defect t r s P) y = S q) :
    ‖curvature s x - curvature s y - tensor (S (p-q))‖ ≤ ε*price t r (p-q) := by
  have ha := h.regular.coeff
  have hb := h.cut.pos
  have hn := h.difference hx hy
  have hm := (h.nonlinear_bound hx hy).2
  have hu : curvature s x - curvature s y - tensor (S (p-q)) =
      (secondOrder s x - secondOrder s y) - tensor (S (defect t r s P x) - S (defect t r s P y)) := by
    rw [split_curvature h.regular.scale,split_curvature h.regular.scale,map_sub S,← he,← hf]
    simp only [change,map_sub,map_add]
    abel
  rw [hu]
  refine (norm_sub_le _ _).trans ((add_le_add hm ((tensor.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left hn (norm_nonneg tensor)))).trans ?_)
  calc
    _ = (‖tensor‖*K^2+1)*(A*b)*‖x-y‖ := by ring
    _ ≤ (‖tensor‖*K^2+1)*(A*b)*(2*K*price t r (p-q)) :=
      mul_le_mul_of_nonneg_left (h.upper hx hy he hf) (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h.cut.target (Freedom.nonneg _ _ _)

theorem slice {u v : U} {f : Y} (hx : ‖x‖ ≤ radius t r s b) (hy : ‖y‖ ≤ radius t r s b)
    (he : change S (defect t r s P) x = S (f,u)) (hf : change S (defect t r s P) y = S (f,v)) :
    ‖curvature s x - curvature s y - (u.val-v.val)‖ ≤ 2*ε*‖u-v‖ := by
  have hu := h.compare_curvature hx hy he hf
  have heq : (f,u) - (f,v) = ((0:Y),u-v) := by simp
  have hep : price t r ((0:Y),u-v) = ‖u-v‖ := by simp [price,profile]
  rw [heq,hep] at hu
  have hv := h.solver.err (u-v)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (tensor (S (0,u-v))) _).trans
    ((add_le_add hu hv).trans (le_of_eq (by ring)))

theorem projection_lower {u v : U} {f g : Y}
    (he : Realizes t r s x (f,u)) (hf : Realizes t r s y (g,v)) :
    ‖u-v‖ ≤ ‖curvature s x - curvature s y‖ := by
  have hh := h.solver.proj.bound (curvature s x - curvature s y)
  rw [map_sub,(h.solver.proj.iff _ u).mpr he.2.2,(h.solver.proj.iff _ v).mpr hf.2.2] at hh
  exact hh

end Patch

end Gromov.Physics.Prescribe
