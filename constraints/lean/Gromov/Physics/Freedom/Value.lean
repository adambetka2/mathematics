module

public import Gromov.Physics.CostLaw.Uniform
public import Gromov.Physics.Freedom.Common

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

open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology
open Einstein.SharpCost Shrinking Projected.Measurements Sensors Frames Obstruction

open Projected.Channels Projected.Bridge Defect

theorem value_response : ∃ C : ℝ, 1 ≤ C ∧ ∀ t r : ℝ, |t| ≤ 1 → |r| ≤ 1/2 →
    ∀ k v, |response (Frames.frame k) t r v| ≤ C * (|weights t k|+|r|) * ‖values v‖ := by
  obtain ⟨C,hc,h⟩ := all_bound
  let D := volumeFactor * (‖Sym2Tensor.symPartCLM‖ * C)
  have hc' : 0 ≤ C := zero_le_one.trans hc
  have hD : 0 ≤ D := mul_nonneg volumeFactor_nonneg (by positivity)
  refine ⟨max 1 (2 * D),le_max_left _ _,fun t r ht hr k v => ?_⟩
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
  apply (mul_le_mul (add_le_add h₁ h₂) (le_refl ‖values v‖) (norm_nonneg _) (by positivity)).trans
  apply le_trans (b := 2 * D * (|weights t k|+|r|) * ‖values v‖) (by ring_nf; exact le_rfl)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (by positivity)) (norm_nonneg _)

theorem value_Q : ∃ C : ℝ, 1 ≤ C ∧ ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ 1/2 →
    ∀ x : X, ‖CostLaw.Q t r (L t r x)‖ ≤ C*‖values x‖ := by
  obtain ⟨C,hc,h⟩ := value_response
  have hc' : 0 < C := lt_of_lt_of_le one_pos hc
  refine ⟨C,hc,fun t r ht hr hr' x => ?_⟩
  apply (Projected.Transfer.normalized_bound hr (weights t) (system t r) (L t r x)
    (by positivity : 0 ≤ C*‖values x‖)).mpr
  intro k
  change |pairing (Frames.frame k) t r (L t r x)| ≤ r^3*(|weights t k|+r)*(C*‖values x‖)
  rw [Defect.weak (Frames.regular k) (cancels k) ht hr hr',abs_mul,abs_pow,abs_of_pos hr]
  have hb : |r| ≤ 1/2 := by rwa [abs_of_pos hr]
  have hw := h t r ht hb k x
  rw [abs_of_pos hr] at hw
  apply (mul_le_mul_of_nonneg_left hw (pow_nonneg hr.le 3)).trans
  exact le_of_eq (by ring)

theorem measured_flat :
    ∃ C : ℝ, 0 < C ∧ ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ 1/2 →
      ∀ x : X, flat x = 0 →
        ‖L t r x‖ + ‖CostLaw.Q t r (L t r x)‖ ≤ C*(r*‖x‖+‖values x‖) := by
  obtain ⟨C,hc,h⟩ := value_Q
  obtain ⟨D,hd,h'⟩ := uniform_perturbation
  refine ⟨max C D,lt_of_lt_of_le one_pos (hc.trans (le_max_left _ _)),
    fun t r ht hr hr' x hx => ?_⟩
  have hu := h' t r ht (by rwa [abs_of_pos hr])
  rw [abs_of_pos hr] at hu
  have he := ((L t r - flat).le_opNorm x).trans (mul_le_mul_of_nonneg_right hu (norm_nonneg _))
  change ‖L t r x - flat x‖ ≤ D*r*‖x‖ at he
  rw [hx,sub_zero,mul_assoc] at he
  rw [mul_add]
  exact add_le_add (he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    ((h t r ht hr hr' x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))

end Gromov.Physics.Freedom
