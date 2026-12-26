module

public import MinimumWidth.Powers.Diagonals
public import MinimumWidth.Powers.Transport

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Wave3.Width.Powers

open PowerSeries Wave3.Width.CK

open Metric Filter Topology

lemma analytic_eval {f : BiSeries} {x : ℝ × ℝ} {r ε : ℝ}
    (hf : GeoBound f r ε) (hx : |x.1| < ε) (hy : |x.2| < r) :
    AnalyticAt ℝ (beval f) x := by
  obtain ⟨t,ht,hte⟩ := exists_between hx
  have ht0 := lt_of_le_of_lt (abs_nonneg _) ht
  have hr := hf.1
  let L : (ℝ × ℝ) → (ℝ × ℝ) := fun w => (w.1/t, w.2/r)
  have hl : AnalyticAt ℝ L x := analyticAt_fst.div_const.prod analyticAt_snd.div_const
  have hu : L x ∈ eball (0 : ℝ × ℝ) (expansion f t r).radius := by
    apply Metric.eball_subset_eball (expansion_bound hf (show |t| < ε by rwa [abs_of_pos ht0]))
    change L x ∈ eball (0 : ℝ × ℝ) (↑(1 : NNReal) : ENNReal)
    rw [eball_coe, Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
    change ‖x.1/t‖ < 1 ∧ ‖x.2/r‖ < 1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, abs_of_pos ht0, abs_of_pos hr]
    exact ⟨(div_lt_one ht0).mpr ht, (div_lt_one hr).mpr hy⟩
  have ha := (FormalMultilinearSeries.analyticOnNhd (p := expansion f t r) _ hu).comp hl
  apply ha.congr
  have h₁ : ∀ᶠ w : ℝ × ℝ in 𝓝 x, |w.1| < ε := continuous_fst.abs.continuousAt.eventually
    (gt_mem_nhds hx)
  have h₂ : ∀ᶠ w : ℝ × ℝ in 𝓝 x, |w.2| < r := continuous_snd.abs.continuousAt.eventually
    (gt_mem_nhds hy)
  filter_upwards [h₁,h₂] with w h₁ h₂
  change (expansion f t r).sum (w.1/t,w.2/r) = _
  unfold FormalMultilinearSeries.sum
  simp_rw [expansion_apply hr ht0 _ w]
  exact (diag_sum (term_bound hf h₁ h₂.le).of_norm).tsum_eq.trans (sum_term hf h₁ h₂.le)

lemma bound_along {f : Sheet} {r ε : ℝ} (h : GeoBound (rows f) r ε) :
    GeoBound (rows (along f)) r ε := by
  obtain ⟨hr,he,M,hm,hf⟩ := h
  refine ⟨hr,he,M*ε,by positivity,?_⟩
  rintro (_|n)
  · rw [rows_zero_index, initial_along, series_zero, wnorm_zero, zero_mul]
    exact ⟨wmem_zero _,by positivity⟩
  rw [rows_along, wnorm_smul_const]
  refine ⟨wmem_smul_const _ (hf n).1,?_⟩
  have hi : |1 / ((n+1 : ℕ) : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity), one_mul]
    simp
  rw [pow_succ, ← mul_assoc, mul_assoc _ (wnorm _ _) (ε^n)]
  apply mul_le_mul_of_nonneg_right _ he.le
  exact (mul_le_of_le_one_left (mul_nonneg (wnorm_nonneg hr.le _) (pow_nonneg he.le n)) hi).trans
    (hf n).2

lemma along_push {p : ℕ} {a b : Sheet} (h : Dx b = push p a (Ds a)) :
    push p (along a) (Ds (along a)) = b - C (initial b) := by
  apply eq_of_derivatives
  · have hs : Dx speed = 0 := by
      simp [speed, pow_two, Derivation.leibniz]
    have hg : Dx (growth p) = 0 := by simp [growth, Derivation.leibniz]
    rw [map_sub, Dx_C, sub_zero, h]
    simp only [push, map_add, Derivation.leibniz, ← Ds_Dx, Dx_along, hs, hg,
      smul_eq_mul, mul_zero, add_zero]
  have hi : initial (C (initial b)) = initial b := constantCoeff_C _
  rw [map_sub, hi, sub_self, push, map_add, map_mul, map_mul, initial_Ds, initial_along, map_zero,
    mul_zero, mul_zero, add_zero]

end Wave3.Width.Powers
end
