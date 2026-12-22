module

public import Gromov.Physics.Transition.Ten

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Transition
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology

open Scaling Shrinking

theorem measured :
    ∃ δ C : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ 1 ≤ C ∧ ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ δ →
      ∃ (R G : Y →L[ℝ] X) (D : Y →L[ℝ] Z),
        Reduction (L t r) G D ∧ (∀ f, L t r (R f) = f) ∧
        ∀ f, (r^3*(|t|+r)) * ‖R f‖ ≤ C * ((r^3*(|t|+r)) * ‖f‖ + ‖D f‖) := by
  obtain ⟨δ,hd,hw⟩ := window
  obtain ⟨C,-,h⟩ := ten hd hw
  let A := max 1 (max (2 * ‖S‖) C)
  have ha : 1 ≤ A := le_max_left _ _
  have hs : 2 * ‖S‖ ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hc : C ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨δ,A,hd.pos,hd.small,ha,fun t r ht hr hrd => ?_⟩
  obtain ⟨G,D,hG⟩ := (hw.2.2 t r ht hr hrd).2
  obtain ⟨B,hB,hb⟩ := h t r ht hr hrd
  refine ⟨G + B.comp D, G, D, hG, ?_, ?_⟩
  · intro f
    change L t r (G f + B (D f)) = f
    rw [map_add,hB,hG.split,sub_add_cancel]
  · intro f
    refine (mul_le_mul_of_nonneg_left (norm_add_le (G f) (B (D f))) (by positivity : 0 ≤ (r^3*(|t|+r)))).trans ?_
    rw [mul_add,mul_add A]
    apply add_le_add
    · rw [mul_left_comm A]
      exact mul_le_mul_of_nonneg_left ((G.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hG.cost.trans hs) (norm_nonneg _))) (by positivity)
    · exact (hb _).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))

theorem upper :
    ∃ δ C : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ 0 < C ∧ ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ δ →
      ∃ R : Y →L[ℝ] X, (∀ f, L t r (R f) = f) ∧
        (∀ f, (r^3*(|t|+r)) * ‖R f‖ ≤ C * ‖f‖) ∧
        (∀ f, moments f = 0 → r^2*(|t|+r) * ‖R f‖ ≤ C * ‖f‖) := by
  obtain ⟨δ,C,hd,hδ,hc,hs⟩ := measured
  obtain ⟨K,hk,hK⟩ := uniform_perturbation
  have hc' : 0 < C := lt_of_lt_of_le one_pos hc
  have hk' : 0 < K := lt_of_lt_of_le one_pos hk
  let A := 2 * ‖moments‖
  let B := A * K * ‖S‖
  have ha : 0 ≤ A := by unfold A; positivity
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨δ,C * (2 + max A B),hd,hδ,by positivity,fun t r ht hr hrd => ?_⟩
  obtain ⟨R,G,D,hG,hR,h⟩ := hs t r ht hr hrd
  have hr' : r ≤ 1 := hrd.trans (hδ.trans (by norm_num))
  have hr3 : r^3 ≤ 1 := pow_le_one₀ hr.le hr'
  have ht2 : |t|+r ≤ 2 := by linarith
  have hr4 : (r^3*(|t|+r)) ≤ 2 := by
    exact (mul_le_of_le_one_left (by positivity) hr3).trans ht2
  refine ⟨R,hR,fun f => (h f).trans ?_,fun f hf => ?_⟩
  · rw [mul_assoc C,add_mul 2]
    apply mul_le_mul_of_nonneg_left _ hc'.le
    exact add_le_add (mul_le_mul_of_nonneg_right hr4 (norm_nonneg _))
      ((D.le_opNorm f).trans (mul_le_mul_of_nonneg_right (hG.bound.trans (le_max_left _ _)) (norm_nonneg _)))
  · have he : ‖L t r - flat‖ ≤ K * r := by
      simpa only [abs_of_pos hr] using hK t r ht ((abs_of_pos hr).le.trans (hrd.trans hδ))
    have hu : ‖D f‖ ≤ r * (max A B * ‖f‖) := by
      have hh := (D - moments).le_opNorm f
      change ‖D f - moments f‖ ≤ _ at hh
      rw [hf,sub_zero] at hh
      refine hh.trans ?_
      calc
        _ ≤ A * (K*r) * ‖S‖ * ‖f‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg f)
          refine hG.drift.trans ?_
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he ha) (norm_nonneg S)
        _ = r * (B * ‖f‖) := by unfold B; ring
        _ ≤ _ := by gcongr; exact le_max_right _ _
    apply le_of_mul_le_mul_left _ hr
    calc
      _ = (r^3*(|t|+r)) * ‖R f‖ := by ring
      _ ≤ C * ((r^3*(|t|+r)) * ‖f‖ + ‖D f‖) := h f
      _ ≤ C * (2*r * ‖f‖ + r * (max A B * ‖f‖)) := by
        have h4 : r^3*(|t|+r) ≤ 2*r := by
          rw [mul_comm 2]
          exact mul_le_mul (by nlinarith [mul_le_mul_of_nonneg_right (pow_le_one₀ hr.le hr' (n := 2)) hr.le]) ht2 (by positivity) hr.le
        gcongr
      _ = _ := by ring

end Gromov.Physics.Transition
