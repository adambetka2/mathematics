module
public import wave3.casimir_scaling.statement
@[expose] public section
noncomputable section
namespace Wave3.Casimir
open YMMassGap.Strings MeasureTheory Filter Topology Real Set

theorem pole_limit {ρ : Measure ℝ} {m : ℝ} (hp : HasIsolatedScalarPole ρ m)
    (hi : Integrable (fun s => exp (-s)) ρ) :
    Tendsto (fun t => -log (correlation ρ t) / t) atTop (𝓝 m) := by
  let a := ({m} : Set ℝ).indicator (fun _ => (1 : ℝ))
  have ha : Integrable a ρ := by
    refine (hi.const_mul (exp m)).mono' (measurable_const.indicator
      (measurableSet_singleton m)).aestronglyMeasurable (Eventually.of_forall fun s => ?_)
    by_cases h : s = m
    · simp [a,h,← exp_add]
    · simp [a,h, (mul_pos (exp_pos m) (exp_pos (-s))).le]
  have pos : 0 < ∫ s, a s ∂ρ := by
    apply (integral_pos_iff_support_of_nonneg (fun s => by
      simp only [a,indicator]; split <;> norm_num) ha).mpr
    exact hp.2.1.trans_le (measure_mono (by simp [a]))
  have low : ∀ᵐ s ∂ρ, m ≤ s := by
    rw [ae_iff]
    simp only [not_le]
    exact hp.2.2.2
  have lim : Tendsto (fun t : ℝ => ∫ s, exp (t*(m-s)) ∂ρ) atTop (𝓝 (∫ s, a s ∂ρ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun s => exp m * exp (-s))
      (Eventually.of_forall fun t => by fun_prop) ?_ (hi.const_mul (exp m)) ?_
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
      filter_upwards [low] with s hs
      rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),← exp_add,exp_le_exp]
      nlinarith
    · filter_upwards [low] with s hs
      rcases hs.eq_or_lt with rfl|h
      · simp [a]
      · simp only [a,indicator_of_notMem (show s ∉ ({m} : Set ℝ) from h.ne')]
        exact tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg (sub_neg.mpr h))
  have e (t : ℝ) : (∫ s, exp (t*(m-s)) ∂ρ) = exp (t*m) * correlation ρ t := by
    rw [correlation,← integral_const_mul]
    congr 1
    funext s
    rw [← exp_add]
    ring_nf
  simp_rw [e] at lim
  have l := (lim.log pos.ne').mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
  rw [mul_zero] at l
  have d := (tendsto_const_nhds (x := m)).sub l
  rw [sub_zero] at d
  apply d.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),lim.eventually (lt_mem_nhds pos)] with t ht h
  have ne : correlation ρ t ≠ 0 := right_ne_zero_of_mul h.ne'
  rw [log_mul (exp_pos _).ne' ne,log_exp]
  field_simp
  ring

theorem measured_limit (F : ConfiningSUNFamily) (N : ℕ) (h : 2 ≤ N)
    (hi : Integrable (fun s => exp (-s)) (F.ρScalar N h)) :
    Tendsto (measured F N h) atTop (𝓝 (eta (suNCasimir N h) (F.m0 N h) (F.sigmaF N h))) := by
  have hw := F.hasSharpTension N h
  have w := hw.2.2.comp (tendsto_id.prodMk tendsto_id)
  have p := pole_limit (F.hasScalarPole N h) hi
  apply (((p.pow 2).div w hw.1.ne').mul_const (casimirRatio (suNCasimir N h))).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp only [Pi.div_apply,Function.comp_apply,id_eq,measured,sq]
  rw [div_mul_div_comm,neg_mul_neg,div_div_div_cancel_right₀ (mul_pos ht ht).ne']

theorem criterion (F : ConfiningSUNFamily)
    (hi : ∀ N h, Integrable (fun s => exp (-s)) (F.ρScalar N h)) :
    ScalarGlueballCasimirConjecture F ↔ CommonLimit F := by
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨c,fun N h => hc N h ▸ measured_limit F N h (hi N h)⟩
  · rintro ⟨c,hc⟩
    exact ⟨c,fun N h => tendsto_nhds_unique (measured_limit F N h (hi N h)) (hc N h)⟩
end Wave3.Casimir
