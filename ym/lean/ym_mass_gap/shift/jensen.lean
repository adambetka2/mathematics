module

public import Mathlib.Analysis.Complex.JensenFormula

/-!
# Pointwise boundary estimates suffice for exponential rates

A logarithmic average loses no exponential rate. The majorant used
here is continuous even where the holomorphic function vanishes.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Metric Real Filter Set MeromorphicOn
open scoped Topology

namespace YMMassGap.Shift.Charge

def majorant (f : ℂ → ℂ) (z : ℂ) := Real.log (max 1 ‖f z‖)

theorem majorant_cont {f : ℂ → ℂ} {s : Set ℂ} (h : ContinuousOn f s) :
    ContinuousOn (majorant f) s :=
  by
    apply ContinuousOn.log
    · fun_prop
    exact fun _ _ => (lt_max_of_lt_left one_pos).ne'

theorem log_disk_inner {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (an : AnalyticOnNhd ℂ f (closedBall 0 |r|)) (ne : f 0 ≠ 0) :
    Real.log ‖f 0‖ ≤ circleAverage (majorant f) 0 r := by
  have as := an.mono sphere_subset_closedBall
  refine le_trans ?_ (circleAverage_mono as.meromorphicOn.circleIntegrable_log_norm
    (ContinuousOn.circleIntegrable hr.le (by simpa only [abs_of_pos hr] using majorant_cont as.continuousOn)) ?_)
  · rw [an.circleAverage_log_norm ne]
    apply le_add_of_nonneg_left
    apply finsum_nonneg
    intro u
    by_cases h : u ∈ closedBall (0:ℂ) |r|
    · by_cases eq : u = 0
      · simp [eq]
      have hp : 0 < ‖(0:ℂ) - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm eq))
      refine mul_nonneg (mod_cast an.divisor_nonneg ..) (log_nonneg ?_)
      rw [← div_eq_mul_inv,one_le_div hp]
      simpa only [mem_closedBall,abs_of_pos hr,dist_eq_norm'] using h
    · simp [h]
  · intro z _
    unfold majorant
    by_cases e : f z = 0
    · simp [e]
    exact log_le_log (norm_pos_iff.mpr e) (le_max_right _ _)

theorem log_disk {f : ℂ → ℂ}
    (d : DifferentiableOn ℂ f (ball 0 1)) (c : ContinuousOn f (closedBall 0 1))
    (ne : f 0 ≠ 0) : Real.log ‖f 0‖ ≤ circleAverage (majorant f) 0 1 := by
  have ct : ContinuousOn (circleAverage (majorant f) 0) (Icc 0 1) := by
    refine Real.ContinuousOn.circleAverage ((majorant_cont c).mono ?_) fun _ h => h.1
    exact fun z h => mem_closedBall.mpr (by rw [dist_eq_norm]; exact h.2)
  have lim : Tendsto (circleAverage (majorant f) 0) (𝓝[<] 1) (𝓝 (circleAverage (majorant f) 0 1)) :=
    (ct 1 (right_mem_Icc.mpr zero_le_one)).mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (mem_of_superset
        (Ico_mem_nhdsLT zero_lt_one) Ico_subset_Icc_self)))
  apply ge_of_tendsto lim
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  apply log_disk_inner hr.1 _ ne
  exact (d.analyticOnNhd isOpen_ball).mono
    (closedBall_subset_ball (by rw [abs_of_pos hr.1]; exact hr.2))

theorem log_vanish {F : ℕ → ℂ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (ct : ∀ n, ContinuousOn (F n) (closedBall 0 1))
    (big : ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ = 1 → ‖F n z‖ ≤ Real.exp (C*n))
    (small : ∀ z : ℂ, ‖z‖ = 1 → ∀ᶠ n in atTop, ‖F n z‖ ≤ 1) :
    Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * circleAverage (majorant (F n)) 0 1) atTop (𝓝 0) := by
  let g (n : ℕ) (t : ℝ) := (n:ℝ)⁻¹ • majorant (F n) (circleMap 0 1 t)
  have hz (t : ℝ) : ‖circleMap 0 1 t‖ = 1 := by simp
  have cg (n) : Continuous (g n) :=
    ((majorant_cont (ct n)).comp_continuous (by fun_prop)
      fun t => mem_closedBall_zero_iff.mpr (hz t).le).const_smul (n:ℝ)⁻¹
  have lim : Tendsto (fun n => ∫ t in (0:ℝ)..(2*π), g n t) atTop (𝓝 0) := by
    conv_rhs => rw [← intervalIntegral.integral_zero (a:=(0:ℝ)) (b:=2*π) (μ:=volume) (E:=ℝ)]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (F:=g) (l:=atTop)
      (a:=0) (b:=2*π) (μ:=volume) (f:=fun _ => (0:ℝ)) (fun _ => C)
      (.of_forall fun n => (cg n).aestronglyMeasurable) ?_ intervalIntegrable_const ?_
    · filter_upwards [big,eventually_gt_atTop 0] with n hn pn
      filter_upwards with t _
      have np : 0 < (n:ℝ) := by exact_mod_cast pn
      have u : 1 ≤ max 1 ‖F n (circleMap 0 1 t)‖ := le_max_left _ _
      have b := log_le_log (zero_lt_one.trans_le u)
        (max_le (Real.one_le_exp_iff.mpr (mul_nonneg hC np.le)) (hn _ (hz t)))
      rw [Real.log_exp] at b
      unfold g majorant
      rw [smul_eq_mul,Real.norm_of_nonneg
        (mul_nonneg (inv_nonneg.mpr np.le) (Real.log_nonneg u)),inv_mul_le_iff₀ np,mul_comm (n:ℝ)]
      exact b
    · filter_upwards with t _
      apply tendsto_const_nhds.congr'
      filter_upwards [small _ (hz t)] with n hn
      simp [g,majorant,max_eq_left hn]
  have h := lim.const_smul (2*π)⁻¹
  simp only [g,intervalIntegral.integral_smul,smul_zero] at h
  simp only [circleAverage,smul_eq_mul] at h ⊢
  simp_rw [mul_left_comm (2*π)⁻¹] at h
  exact h

/-- A different threshold n is allowed for every boundary point. -/
theorem pointwise_rate {F : ℕ → ℂ → ℂ} {K α β : ℝ} (ha : 0 ≤ α) (hb : β < α)
    (diff : ∀ n, DifferentiableOn ℂ (F n) (ball 0 1))
    (ct : ∀ n, ContinuousOn (F n) (closedBall 0 1))
    (big : ∀ n, ∀ z : ℂ, ‖z‖ = 1 → ‖F n z‖ ≤ K)
    (small : ∀ z : ℂ, ‖z‖ = 1 → ∀ᶠ n : ℕ in atTop, Real.exp (α*n)*‖F n z‖ ≤ 1) :
    ∀ᶠ n in atTop, ‖F n 0‖ ≤ Real.exp (-β*n) := by
  let G (n : ℕ) (z : ℂ) := (Real.exp (α*n):ℂ)*F n z
  have gn n z : ‖G n z‖ = Real.exp (α*n)*‖F n z‖ := by
    unfold G
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_exp]
  have cg (n) : ContinuousOn (G n) (closedBall 0 1) := continuousOn_const.mul (ct n)
  have h : Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * circleAverage (majorant (G n)) 0 1)
      atTop (𝓝 0) := by
    apply log_vanish (show 0 ≤ α+1 by linarith) cg
    · filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop K)] with n hn
      intro z hz
      rw [gn,add_mul,one_mul,Real.exp_add]
      exact mul_le_mul_of_nonneg_left ((big n z hz).trans (hn.trans (by linarith [Real.add_one_le_exp n] : (n:ℝ) ≤ Real.exp n)))
        (Real.exp_pos _).le
    · simpa only [gn] using small
  filter_upwards [h.eventually (gt_mem_nhds (sub_pos.mpr hb)),eventually_gt_atTop 0] with n hn pn
  have pos : 0 < (n:ℝ) := by exact_mod_cast pn
  by_contra! hbad
  have hz : Real.exp ((α-β)*n) < ‖G n 0‖ := by
    rw [gn,sub_eq_add_neg,add_mul,Real.exp_add]
    exact mul_lt_mul_of_pos_left hbad (Real.exp_pos _)
  have ne := norm_pos_iff.mp ((Real.exp_pos _).trans hz)
  have s := log_disk (f:=G n) ((differentiable_const _).differentiableOn.mul (diff n)) (cg n) ne
  have gt := log_lt_log (Real.exp_pos _) hz
  rw [Real.log_exp] at gt
  exact (not_lt.mpr (gt.le.trans s)) (by
    rw [mul_comm (α-β)]
    exact (inv_mul_lt_iff₀ pos).mp hn)

end YMMassGap.Shift.Charge
