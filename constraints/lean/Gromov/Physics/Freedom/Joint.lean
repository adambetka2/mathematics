module

public import Gromov.Physics.Freedom.Window
public import Gromov.Physics.CostLaw.Three
public import Gromov.Physics.WeakConstraint.Solutions

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Freedom
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Shrinking Gromov.Physics.Dilation Curvature
open scoped Topology
open Filter
open Modes Obstruction
open scoped NNReal

open CostLaw WeakConstraint

variable {U : Submodule ℝ Out} {P : Out →L[ℝ] U} {t r C D K ε : ℝ}
  {R : Y →L[ℝ] X} {J : U →L[ℝ] X}

def joint (t r : ℝ) (P : Out →L[ℝ] U) : X →L[ℝ] Y × U :=
  (L t r).prod (P.comp tensor)

def price (t r : ℝ) (y : Y × U) : ℝ := profile t r y.1 + ‖y.2‖

theorem nonneg (t r : ℝ) (y : Y × U) : 0 ≤ price t r y := by unfold price profile; positivity

def assemble (R : Y →L[ℝ] X) (J : U →L[ℝ] X) (P : Out →L[ℝ] U) : Y × U →L[ℝ] X :=
  let Z := R.comp (ContinuousLinearMap.fst ℝ Y U)
  Z + J.comp ((ContinuousLinearMap.snd ℝ Y U) - P.comp (tensor.comp Z))

theorem assembly (y : Y × U) :
    assemble R J P y = R y.1 + J (y.2 - P (tensor (R y.1))) := rfl

theorem combined (hR : ∀ f, L t r (R f) = f) (hJ : Lift t r D ε P J) (y : Y × U) :
    joint t r P (assemble R J P y) = y := by
  refine Prod.ext ?_ ?_
  · change L t r (assemble R J P y) = _
    rw [assembly,map_add,hR,hJ.kernel,add_zero]
  · change P (tensor (assemble R J P y)) = _
    rw [assembly,map_add,map_add,hJ.exact,add_sub_cancel]

theorem pickup (hJ : Lift t r D ε P J) (u : U) :
    ‖tensor (assemble R J P (0,u)) - u.val‖ ≤ ε*‖u‖ := by
  simpa only [assembly,map_zero,sub_zero,zero_add] using! (show
    ‖tensor (J u) - u.val‖ ≤ ε*‖u‖ from hJ.approx _)

theorem low (hR : Projected.Transfer.Solves (L t r) (Q t r) R C) (hP : Projection U P)
    (x : X) : price t r (joint t r P x) ≤ (2*C+‖tensor‖)*‖x‖ := by
  rw [add_mul]
  exact add_le_add (hR.lower _) ((hP.bound _).trans (tensor.le_opNorm _))

def rate (C D : ℝ) := (1+D*‖tensor‖)*(14*C^3)+D

theorem rate_pos (hc : 1 ≤ C) (hD : 0 < D) : 0 < rate C D := by
  have hc' : 0 < C := lt_of_lt_of_le one_pos hc
  unfold rate
  positivity

theorem high (hc : 1 ≤ C) (hD : 0 < D)
    (hR : Projected.Transfer.Solves (L t r) (Q t r) R C)
    (hP : Projection U P) (hJ : Lift t r D ε P J) (y : Y × U) :
    ‖assemble R J P y‖ ≤ rate C D * price t r y := by
  have hc' : 0 < C := lt_of_lt_of_le one_pos hc
  have he : ‖P (tensor (R y.1))‖ ≤ ‖tensor‖ * ‖R y.1‖ := (hP.bound _).trans (tensor.le_opNorm _)
  have hn := (norm_sub_le y.2 _).trans (add_le_add le_rfl he)
  have hx := (hJ.bound _).trans (mul_le_mul_of_nonneg_left hn hD.le)
  have hu : ‖R y.1‖ ≤ 14*C^3*profile t r y.1 := hR.upper _
  rw [assembly]
  refine (norm_add_le _ _).trans ((add_le_add le_rfl hx).trans ?_)
  calc
    _ = (1+D*‖tensor‖)*‖R y.1‖ + D*‖y.2‖ := by ring
    _ ≤ (1+D*‖tensor‖)*(14*C^3*profile t r y.1) + D*‖y.2‖ := by gcongr
    _ ≤ _ := by
      unfold rate price
      have hp : 0 ≤ profile t r y.1 := by unfold profile; positivity
      rw [← mul_assoc (1+D*‖tensor‖) (14*C^3) (profile t r y.1),
        add_mul ((1+D*‖tensor‖)*(14*C^3)) D]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg y.2))
        (by positivity)) (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hp) hD.le)

end Gromov.Physics.Freedom
