module

public import MassGap.Bending.Square

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real Filter Topology
namespace YMMassGap.Bending.Difference

def mask (h E : ℝ) := 1-exp (-h*E)

def wave (h : ℝ) (k : ℕ) (t E : ℝ) := mask h E ^ k * exp (-t*E)

def D (S : Spectrum) (h : ℝ) (k : ℕ) (t : ℝ) := ∫ E, wave h k t E ∂S.μ

variable (S : Spectrum) {h t B E : ℝ} (k : ℕ)

theorem ht_mask (hh : 0 < h) (he : 0 < E) : 0 < mask h E := by
  unfold mask
  rw [sub_pos,exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (by linarith) he

theorem positive (hh : 0 < h) (he : 0 < E) : 0 < wave h k t E :=
  mul_pos (pow_pos (ht_mask hh he) _) (exp_pos _)

theorem integrable (hh : 0 < h) (ht : S.cut < t) :
    Integrable (wave h k t) S.μ := by
  refine (S.finite t ht).mono'
    (show Continuous (wave h k t) by unfold wave mask;fun_prop).aestronglyMeasurable ?_
  filter_upwards [S.lower] with E he
  have he' := S.nonneg.trans he
  have ha : 0 ≤ mask h E := sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith))
  have hb : mask h E ≤ 1 := sub_le_self _ (exp_pos _).le
  unfold wave
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (exp_pos _).le (pow_le_one₀ ha hb)

theorem zero : D S h 0 t = S.D t := by simp [D,wave,Spectrum.D]

theorem step (hh : 0 < h) (ht : S.cut < t) :
    D S h (k+1) t = D S h k t - D S h k (t+h) := by
  unfold D
  rw [← integral_sub (integrable S k hh ht) (integrable S k hh (by linarith))]
  congr 1
  funext E
  simp only [wave,pow_succ,mask,neg_add,add_mul,exp_add]
  ring

theorem four (hh : 0 < h) (ht : S.cut < t) :
    D S h 4 t = S.D t-4*S.D (t+h)+6*S.D (t+2*h)-4*S.D (t+3*h)+S.D (t+4*h) := by
  have ha : S.cut < t+h := by linarith
  have hb : S.cut < t+h+h := by linarith
  have hc : S.cut < t+h+h+h := by linarith
  rw [step S 3 hh ht,step S 2 hh ht,step S 2 hh ha,
    step S 1 hh ht,step S 1 hh ha,step S 1 hh hb,
    step S 0 hh ht,step S 0 hh ha,step S 0 hh hb,step S 0 hh hc]
  simp only [zero,show t+h+h=t+2*h by ring,show t+2*h+h=t+3*h by ring,
    show t+3*h+h=t+4*h by ring]
  ring

theorem pos (hx : S.Excited) (hh : 0 < h) (ht : S.cut < t) :
    0 < D S h k t := by
  unfold D
  rw [integral_pos_iff_support_of_nonneg_ae (by filter_upwards [hx] with E he using
    (positive k hh he).le) (integrable S k hh ht)]
  refine (S.thick (S.edge+1) (by linarith)).trans_le (measure_mono_ae ?_)
  filter_upwards [hx] with E he using fun _ => (positive k hh he).ne'

theorem floor (hx : S.Excited) (hh : 0 < h) (hB : S.edge < B) :
    ∃ c : ℝ, 0 < c ∧ ∀ t, S.cut+1 ≤ t → c*exp (-t*B) ≤ D S h k t := by
  let a := S.cut+1
  have ha : S.cut < a := by unfold a;linarith
  refine ⟨∫ E in Iic B, wave h k a E ∂S.μ,?_,?_⟩
  · rw [setIntegral_pos_iff_support_of_nonneg_ae (by
      filter_upwards [ae_restrict_of_ae hx] with E he using (positive k hh he).le)
      (integrable S k hh ha).integrableOn]
    refine (S.thick B hB).trans_le (measure_mono_ae ?_)
    filter_upwards [hx] with E he using fun hE => ⟨(positive k hh he).ne',hE⟩
  · intro t ht
    have h₀ : a ≤ t := ht
    have hi := integrable S k hh (ha.trans_le h₀)
    rw [← integral_mul_const]
    apply le_trans _ (setIntegral_le_integral (s:=Iic B) hi
      (by filter_upwards [hx] with E he using (positive k hh he).le))
    refine integral_mono_ae (((integrable S k hh ha).mul_const _).integrableOn)
      hi.integrableOn ?_
    filter_upwards [ae_restrict_of_ae hx,ae_restrict_mem measurableSet_Iic] with E he hE
    unfold wave
    rw [mul_assoc,← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (pow_nonneg (ht_mask hh he).le k)
    nlinarith only [mul_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr (show E ≤ B from hE)),
      mul_nonneg (S.cut_nonneg.trans ha.le) (S.nonneg.trans hB.le)]

theorem shifted (hx : S.Excited) (hh : 0 < h) (ht : S.cut < t) :
    D S h k (2*t) ≤ D S h k t * exp (-t*S.edge) := by
  have hp := S.cut_nonneg.trans_lt ht
  unfold D
  rw [← integral_mul_const]
  refine integral_mono_ae (integrable S k hh (by linarith)) ((integrable S k hh ht).mul_const _) ?_
  filter_upwards [S.lower,hx] with E he he'
  unfold wave
  rw [mul_assoc,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) (pow_nonneg (ht_mask hh he').le k)

theorem suppress (hh : 0 < h) (he : 0 < E) (ht : 0 < t) :
    t^k * wave h k t E ≤ (2*h)^k*(k.factorial:ℝ)*exp (-(t/2)*E) := by
  let x := t/2*E
  have hx : 0 ≤ x := by unfold x;positivity
  have hm := ht_mask hh he
  have hm' : mask h E ≤ h*E := by unfold mask;linarith only [Real.add_one_le_exp (-h*E)]
  have heq : t*mask h E ≤ (2*h)*x := by
    unfold x
    linarith only [mul_le_mul_of_nonneg_left hm' ht.le]
  have h₁ := pow_le_pow_left₀ (by positivity) heq k
  rw [mul_pow,mul_pow] at h₁
  have h₂ := (div_le_iff₀ (by positivity : 0 < (k.factorial:ℝ))).mp
    (Real.pow_div_factorial_le_exp _ hx k)
  unfold wave
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right
    (h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))) (exp_pos _).le).trans_eq ?_
  rw [show (2*h)^k*(exp x*k.factorial)*exp (-t*E) =
    (2*h)^k*k.factorial*(exp x*exp (-t*E)) by ring,← exp_add]
  rw [show x+ -t*E = -(t/2)*E by unfold x;ring]

theorem budget (hx : S.Excited) (hh : 0 < h) (ht : S.cut < t/2) :
    t^k * D S h k t ≤ (2*h)^k*(k.factorial:ℝ)*S.D (t/2) := by
  have hp := S.cut_nonneg.trans_lt ht
  unfold D Spectrum.D
  rw [← integral_const_mul,← integral_const_mul]
  refine integral_mono_ae ((integrable S k hh (by linarith)).const_mul _) ((S.finite _ ht).const_mul _) ?_
  filter_upwards [hx] with E he using suppress k hh he (by linarith)

theorem fades (hx : S.Excited) (hh : 0 < h) :
    Tendsto (fun t => t^k * D S h k t) atTop (𝓝 0) := by
  have h₀ : Tendsto (fun t : ℝ => t/2) atTop atTop := by
    simp_rw [div_eq_mul_inv]
    exact tendsto_id.atTop_mul_const (by norm_num)
  have he := ((S.decay hx).comp h₀).const_mul ((2*h)^k*(k.factorial:ℝ))
  rw [mul_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
  · filter_upwards [eventually_gt_atTop S.cut] with t ht using
      mul_nonneg (pow_nonneg (S.cut_nonneg.trans ht.le) _) (pos S k hx hh ht).le
  · filter_upwards [h₀.eventually (eventually_gt_atTop S.cut)] with t ht using budget S k hx hh ht

end YMMassGap.Bending.Difference
