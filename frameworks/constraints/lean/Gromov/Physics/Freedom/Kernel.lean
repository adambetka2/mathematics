module

public import Gromov.Physics.Freedom.Projection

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

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {A : Out →L[ℝ] F} {U : Submodule ℝ Out} {B : U →L[ℝ] X}
  {t r C D M : ℝ} {R : Y →L[ℝ] X}

variable {P : Out →L[ℝ] U} {ε : ℝ}

structure Lift (t r D ε : ℝ) (P : Out →L[ℝ] U) (J : U →L[ℝ] X) : Prop where
  kernel : ∀ u, L t r (J u) = 0
  exact : ∀ u, P (tensor (J u)) = u
  bound : ∀ u, ‖J u‖ ≤ D*‖u‖
  approx : ∀ u, ‖tensor (J u) - u.val‖ ≤ ε*‖u‖

theorem correct (g : Base A D M U B) (hD : 0 < D) (hp : Projection U P)
    (hR : ∀ f, L t r (R f) = f) (hε : 0 < ε) (hε' : ε ≤ 1) (hs : ‖tensor‖*ε ≤ 1/2)
    (he : ∀ u, ‖R (L t r (B u))‖ ≤ ε*‖u‖) :
    ∃ J : U →L[ℝ] X, Lift t r (2*(D+1)) (4*‖tensor‖*ε) P J := by
  let _ : CompleteSpace U := g.closed.completeSpace_coe
  let V := B - R.comp ((L t r).comp B)
  have heq (u : U) : V u = B u - R (L t r (B u)) := rfl
  have hn (u) : ‖V u‖ ≤ (D+1)*‖u‖ := by
    rw [heq,add_mul,one_mul]
    exact (norm_sub_le _ _).trans (add_le_add (g.bound _)
      ((he u).trans (mul_le_of_le_one_left (norm_nonneg _) hε')))
  have hb (u : U) : ‖tensor (V u) - u.val‖ ≤ ‖tensor‖*ε*‖u‖ := by
    rw [heq,map_sub,g.right,sub_right_comm,sub_self,zero_sub,norm_neg,mul_assoc]
    exact (tensor.le_opNorm _).trans (mul_le_mul_of_nonneg_left (he u) (norm_nonneg tensor))
  let E := (P.comp (tensor.comp V)) - ContinuousLinearMap.id ℝ U
  have hE : ‖E‖ ≤ 1/2 := by
    refine E.opNorm_le_bound (by norm_num) fun u => ?_
    have hh := hp.bound (tensor (V u) - u.val)
    rw [map_sub,hp.fixed] at hh
    exact hh.trans ((hb u).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _)))
  obtain ⟨G,hG,hg⟩ := Einstein.SharpCost.remove_error E hE
  have hu (u) : ‖G u‖ ≤ 2*‖u‖ := (G.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
  have hi (u) : P (tensor (V (G u))) = u := by
    have hh := hG u
    change G u + (P (tensor (V (G u))) - G u) = u at hh
    rwa [add_sub_cancel] at hh
  refine ⟨V.comp G,fun u => ?_,hi,fun u => ?_,fun u => ?_⟩
  · rw [ContinuousLinearMap.comp_apply,heq,map_sub,hR,sub_self]
  · exact (hn (G u)).trans ((mul_le_mul_of_nonneg_left (hu u) (by positivity : 0 ≤ D+1)).trans
      (le_of_eq (by ring)))
  · have hh := hp.error (tensor (V (G u))) (G u)
    rw [hi] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left ((hb (G u)).trans
      (mul_le_mul_of_nonneg_left (hu u) (by positivity))) (by norm_num : (0:ℝ) ≤ 2)).trans
        (le_of_eq (by ring)))

end Gromov.Physics.Freedom
