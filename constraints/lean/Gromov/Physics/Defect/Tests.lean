module

public import Gromov.Physics.Defect.Weak
public import Gromov.Physics.Moments.Calibrate

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Defect
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology
open Einstein.SharpCost Shrinking Projected.Measurements Sensors Frames Obstruction

open Projected.Channels Projected.Bridge

theorem uniform_response : ∃ C : ℝ, 1 ≤ C ∧ ∀ t r : ℝ, |t| ≤ 1 → |r| ≤ 1/2 →
    ∀ k v, |response (Frames.frame k) t r v| ≤ C * (|weights t k|+|r|) * ‖v‖ := by
  obtain ⟨C,hc,h⟩ := all_bound
  let D := volumeFactor * (‖Sym2Tensor.symPartCLM‖ * C)
  have hc' : 0 ≤ C := zero_le_one.trans hc
  have hD : 0 ≤ D := mul_nonneg volumeFactor_nonneg (by positivity)
  refine ⟨max 1 (2 * D * ‖values‖),le_max_left _ _,fun t r ht hr k v => ?_⟩
  have htest (T : Vec 3 → SMat 3) (hT : ContinuousOn T ball)
      (hm : ∀ x ∈ ball, ‖T x‖ ≤ C*(|weights t k|+|r|)) :
      ‖onB (sym T)‖ ≤ D * (|weights t k|+|r|) := by
    unfold D
    rw [mul_assoc, mul_assoc]
    exact onB_bound (sym_cont hT) (by positivity) fun x hx =>
      (Sym2Tensor.symPartCLM.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hm x hx) (norm_nonneg _))
  obtain ⟨ha,hb⟩ := continuous_pair (Frames.regular k) ht hr
  have h₁ := htest _ ha fun x hx => (norm_fst_le _).trans (h t r ht hr x hx k)
  have h₂ := htest _ hb fun x hx => (norm_snd_le _).trans (h t r ht hr x hx k)
  apply (paired_bound _ _ (values v)).trans
  apply (mul_le_mul (add_le_add h₁ h₂) (values.le_opNorm v) (norm_nonneg _) (by positivity)).trans
  apply le_trans (b := 2 * D * ‖values‖ * (|weights t k|+|r|) * ‖v‖) (by ring_nf; exact le_rfl)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (by positivity)) (norm_nonneg _)

theorem uniform : ∃ C : ℝ, 1 ≤ C ∧ ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ 1/2 →
    Residual t r C (system t r) := by
  obtain ⟨C,hc,h⟩ := uniform_response
  refine ⟨C,hc,fun t r ht hr hr' v k => ?_⟩
  change |pairing (Frames.frame k) t r (L t r v)| ≤ r^3*(|weights t k|+r)*(C*‖v‖)
  rw [weak (Frames.regular k) (cancels k) ht hr hr',abs_mul,abs_pow,abs_of_pos hr]
  have hb : |r| ≤ 1/2 := by rwa [abs_of_pos hr]
  have hw := h t r ht hb k v
  rw [abs_of_pos hr] at hw
  apply (mul_le_mul_of_nonneg_left hw (pow_nonneg hr.le 3)).trans
  exact le_of_eq (by ring)

theorem tests : ∃ η K, 0 < η ∧ 1 ≤ K ∧ HasTests L system η K := by
  obtain ⟨C,_,h⟩ := uniform
  exact Moments.solve_tests (matches_all 1) one_pos (by norm_num : (0:ℝ)<1/2) h

end Gromov.Physics.Defect
