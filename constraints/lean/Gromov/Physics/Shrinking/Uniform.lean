module

public import Gromov.Physics.Shrinking.Vacuum
public import Mathlib.Analysis.Normed.Operator.NormedSpace

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Shrinking
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace

abbrev Box := ℝ × ℝ × Vec 3
def patch : Set Box := Set.Icc (-1) 1 ×ˢ (Set.Icc (-(1/2)) (1/2) ×ˢ ball)

theorem patch_compact : IsCompact patch :=
  isCompact_Icc.prod (isCompact_Icc.prod (closedBallE_isCompact 1))

def params (w : Box) : Param := (w.2.1, bg w.1 w.2.1 w.2.2)

theorem params_continuous : ContinuousOn params patch := by
  intro p hp
  let f : Box → ℝ × Vec 3 := fun w => (w.1, w.2.1 • w.2.2)
  have he := (frame_continuous (f p) (in_chart (r := p.2.1) (abs_le.mpr hp.2.1) hp.2.2)).comp
    (f := f) (show ContinuousAt f p by unfold f; fun_prop)
  exact ((continuousAt_fst.comp (f := fun q : Box => q.2) continuousAt_snd).prodMk he).continuousWithinAt

theorem uniform_coeff : ∃ C : ℝ, 0 ≤ C ∧ ∀ t r : ℝ, |t| ≤ 1 → |r| ≤ 1/2 →
    ∀ x ∈ ball, ‖coeff r (bg t r) x‖ ≤ C := by
  have hm : ContinuousOn (fun p : Box => coeff p.2.1 (bg p.1 p.2.1) p.2.2) patch :=
    (continuous_coeffH.prodMk continuous_coeffM).comp_continuousOn params_continuous
  let Q : Set (Box × J) := patch ×ˢ Metric.closedBall 0 1
  have hh : ContinuousOn (fun p : Box × J => coeff p.1.2.1 (bg p.1.1 p.1.2.1) p.1.2.2) Q :=
    hm.comp continuousOn_fst (fun _ hx => hx.1)
  have he : ContinuousOn (fun p : Box × J =>
      ((coeff p.1.2.1 (bg p.1.1 p.1.2.1) p.1.2.2).1 p.2,
       (coeff p.1.2.1 (bg p.1.1 p.1.2.1) p.1.2.2).2 p.2)) Q :=
    (hh.fst.clm_apply continuousOn_snd).prodMk (hh.snd.clm_apply continuousOn_snd)
  have hQ : IsCompact Q := patch_compact.prod (isCompact_closedBall _ _)
  obtain ⟨C,h⟩ := hQ.exists_bound_of_continuousOn he
  refine ⟨max C 0, le_max_right _ _, fun t r ht hr x hx => ?_⟩
  have hu (u : J) (hu : ‖u‖ = 1) := h ((t,r,x),u)
    ⟨⟨abs_le.mp ht, abs_le.mp hr, hx⟩, by simpa [Metric.mem_closedBall] using hu.le⟩
  apply max_le <;> apply ContinuousLinearMap.opNorm_le_of_unit_norm (le_max_right _ _) <;>
    intro u hu'
  · exact (norm_fst_le _).trans ((hu u hu').trans (le_max_left _ _))
  · exact (norm_snd_le _).trans ((hu u hu').trans (le_max_left _ _))

theorem uniform_perturbation : ∃ C : ℝ, 1 ≤ C ∧ ∀ t r : ℝ,
    |t| ≤ 1 → |r| ≤ 1/2 → ‖L t r - flat‖ ≤ C * |r| := by
  obtain ⟨C,hc,h⟩ := uniform_coeff
  exact ⟨max 1 (C*‖jet‖),le_max_left _ _,fun t r ht hr =>
    (perturb (bg_continuous t hr) hc (h t r ht hr)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))⟩

theorem vacuum_reduction :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ ∀ t r : ℝ, |t| ≤ 1 → |r| ≤ δ →
      ∃ (G : Y →L[ℝ] X) (D : Y →L[ℝ] Z), Reduction (L t r) G D := by
  obtain ⟨C,hc,h⟩ := uniform_perturbation
  have hc' : 0 < C := lt_of_lt_of_le one_pos hc
  let δ := (1/2 : ℝ) / (C * (‖S‖ + 1))
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨min δ (1/2), lt_min hd (by norm_num), min_le_right _ _, fun t r ht hr =>
    reduction _ ?_⟩
  have he := le_min_iff.mp hr
  have hh : |r| * (C * (‖S‖ + 1)) ≤ 1/2 := (le_div_iff₀ (by positivity)).mp he.1
  calc
    _ ≤ (C * |r|) * (‖S‖ + 1) := by
      exact mul_le_mul (h t r ht he.2) (by linarith) (norm_nonneg S) (by positivity)
    _ = |r| * (C * (‖S‖ + 1)) := by ring
    _ ≤ _ := hh

end Gromov.Physics.Shrinking
