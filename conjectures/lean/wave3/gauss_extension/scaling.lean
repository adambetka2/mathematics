module
public import wave3.gauss_extension.statement
@[expose] public section
noncomputable section
namespace Wave3.Gauss
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology Pointwise
variable {Ω : Set X} {F : X → ℝ}

/-- Differentiate the exterior integral on a fixed set, with the variation
put entirely in the compactly supported integrand. -/
lemma scaling_deriv (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (h : ContDiff ℝ 1 F) (hk : HasCompactSupport F) :
    Integrable (fun x => fderiv ℝ F x x) μ ∧
    HasDerivAt (fun t : ℝ => ∫ x, F (t • x) ∂μ) (∫ x, fderiv ℝ F x x ∂μ) 1 := by
  let G (t : ℝ) (x : X) := fderiv ℝ F (t • x) x
  have hc := h.continuous_fderiv (by simp)
  have hc' : Continuous (fun p : ℝ × X => G p.1 p.2) := by unfold G; fun_prop
  obtain ⟨r,hr⟩ := (hk.fderiv ℝ).isCompact.isBounded.subset_closedBall (0:X)
  let K := closedBall (0:X) (2*r)
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (hc'.continuousOn (s := Icc (1/2:ℝ) 2 ×ˢ K))
  have hdom : Integrable (K.indicator fun _ => B) μ :=
    (integrable_indicator_iff measurableSet_closedBall).mpr (integrableOn_const (C := B) (μ := μ) (hK.measure_lt_top.ne))
  have hb (x : X) (t : ℝ) (ht : t ∈ Icc (1/2:ℝ) 2) :
      ‖G t x‖ ≤ K.indicator (fun _ => B) x := by
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      exact hB (t,x) ⟨ht,hx⟩
    rw [indicator_of_notMem hx]
    have hz : fderiv ℝ F (t • x) = 0 := by
      by_contra hn
      have hh := hr (subset_closure (Function.mem_support.mpr hn))
      simp only [K,mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (by linarith [ht.1] : 0 ≤ t)] at hh hx
      nlinarith [ht.1,norm_nonneg x]
    simp [G,hz]
  have hd (x : X) (t : ℝ) : HasDerivAt (fun u : ℝ => F (u • x)) (G t x) t := by
    have d := ((h.differentiable (by simp) (t • x)).hasFDerivAt).comp_hasDerivAt t
      ((hasDerivAt_id' t).smul_const x)
    simpa [G,Function.comp_def] using d
  have hi : Integrable (fun x : X => F ((1:ℝ) • x)) μ := by
    simpa using (h.continuous.integrable_of_hasCompactSupport (μ := μ) hk)
  have hm (t : ℝ) : Continuous (fun x : X => F (t • x)) := h.continuous.comp (by fun_prop)
  have hm' : Continuous (G 1) := by unfold G; fun_prop
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x => F (t • x)) (F' := G) (Icc_mem_nhds (by norm_num : (1/2:ℝ) < 1)
      (by norm_num : (1:ℝ) < 2)) (Eventually.of_forall fun t => (hm t).aestronglyMeasurable)
    hi hm'.aestronglyMeasurable (Eventually.of_forall hb) hdom
    (Eventually.of_forall fun x t _ => hd x t)
  simpa only [G,one_smul] using H

lemma scaling (ho : Exterior Ω) (h : ContDiff ℝ 1 F) (hk : HasCompactSupport F)
    (hp : ∀ x, 0 ≤ F x) :
    4 * (∫ x in Ω, F x) + (∫ x in Ω, fderiv ℝ F x x) ≤ 0 := by
  let f (t : ℝ) := t^4 * ∫ x in Ω, F (t • x)
  have he (t : ℝ) (ht : 0 < t) : f t = ∫ x in t • Ω, F x := by
    unfold f; rw [Measure.setIntegral_comp_smul_of_pos volume F Ω ht]
    simp only [X,finrank_euclideanSpace,Fintype.card_fin,smul_eq_mul]
    rw [← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
  have hm : AntitoneOn f (Ioi 0) := by
    intro a ha b hb hab
    rw [he a ha,he b hb]
    apply setIntegral_mono_set (h.continuous.integrable_of_hasCompactSupport hk).integrableOn
      (Eventually.of_forall hp)
    apply Eventually.of_forall
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨(b/a) • x,ho x hx _ ((one_le_div (show 0 < a from ha)).mpr hab),
      by dsimp only; rw [smul_smul,mul_div_cancel₀ _ (ne_of_gt ha)]⟩
  have hd := ((hasDerivAt_id' (1:ℝ)).pow 4).mul (scaling_deriv (volume.restrict Ω) h hk).2
  have hh := hm.derivWithin_nonpos (x := 1)
  have H := (hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ioi 0 _ (by norm_num : (1:ℝ) ∈ Ioi 0))).symm.le.trans hh
  simpa using H
end Wave3.Gauss
