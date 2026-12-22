module

public import MassGap.Feedback.Saturation
public import MassGap.Feedback.Rigidity

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology Real YMMassGap.Bending
open scoped RealInnerProductSpace
namespace YMMassGap.Feedback

theorem scalar_cost {u : ℝ} (hu : 0 ≤ u) :
    3/2 - 2*exp (-u) + exp (-u)^2/2 ≤ u := by
  have hp := exp_pos (-u)
  have he := mul_le_mul_of_nonneg_right (Slab.exp_trapezoid hu) hp.le
  have hi : exp u * exp (-u) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
  have hl : exp (-u) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hu)
  apply le_of_mul_le_mul_right _ (show 0 < 1+exp (-u) by positivity)
  linarith only [he,hi,congrArg (fun z : ℝ => u*z) hi,pow_nonneg (sub_nonneg.mpr hl) 3]

variable (S : Spectrum) {t h : ℝ}

def tilted (t h : ℝ) := S.D (t+h) / S.D t

def trial (t h : ℝ) := 3/2 - 2 * tilted S t h + tilted S t (2*h)/2

theorem trial_upper (ht : S.cut < t) (hh : 0 < h) :
    trial S t h ≤ h * S.M t := by
  have h₀ := S.finite t ht
  have h₁ := S.finite (t+h) (by linarith)
  have h₂ := S.finite (t+2*h) (by linarith)
  have he : 3/2*S.D t - 2*S.D (t+h) + (1/2)*S.D (t+2*h) ≤ h*S.N t := by
    unfold Spectrum.D Spectrum.N
    have hi : Integrable (fun E => 3/2*exp (-t*E) - 2*exp (-(t+h)*E)) S.μ :=
      (h₀.const_mul (3/2:ℝ)).sub (h₁.const_mul (2:ℝ))
    rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,← integral_const_mul,
        ← integral_sub (h₀.const_mul _) (h₁.const_mul _),
        ← integral_add hi (h₂.const_mul (1/2:ℝ))]
    refine integral_mono_ae (hi.add (h₂.const_mul (1/2:ℝ)))
      ((S.moment ht).const_mul h) ?_
    filter_upwards [S.lower] with E hE
    have hu := mul_le_mul_of_nonneg_right
      (scalar_cost (mul_nonneg hh.le (S.nonneg.trans hE))) (exp_pos (-t*E)).le
    have e₁ : exp (-(t+h)*E) = exp (-(h*E))*exp (-t*E) := by
      rw [← exp_add]; congr 1; ring
    have e₂ : exp (-(t+2*h)*E) = exp (-(h*E))^2*exp (-t*E) := by
      rw [sq,← exp_add,← exp_add]; congr 1; ring
    rw [e₁,e₂]
    linarith only [hu]
  unfold trial tilted Spectrum.M
  have hd := S.pos ht
  field_simp
  linarith only [he]

theorem tilted_cost (ht : S.cut < t) :
    Tendsto (slopeCost (tilted S t)) (𝓝[>] 0) (𝓝 (S.M t)) := by
  have h₀ : HasDerivAt S.D (-S.N t) (t+(0:ℝ)) := by simpa using S.deriv ht
  have h₁ : HasDerivAt (tilted S t) (-S.M t) 0 := by
    simpa only [tilted,Spectrum.M,Function.comp_def,zero_add,mul_one,neg_div] using!
      (h₀.comp 0 ((hasDerivAt_const (0:ℝ) t).add (hasDerivAt_id' (0:ℝ)))).div_const (S.D t)
  have h₂ := ((hasDerivAt_iff_tendsto_slope.mp h₁).mono_left (nhdsGT_le_nhdsNE 0)).neg
  rw [neg_neg] at h₂
  apply h₂.congr'
  exact Eventually.of_forall fun x => by simp [slope_def_field,slopeCost,← neg_div]

theorem residual_trial {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {K : Submodule ℝ H} [K.HasOrthogonalProjection]
    (B : Slice H K (corr S h t) (corr S (2*h) t)) :
    flexibility K B.mid ≤ trial S t h := by
  have hu := midpoint K B.lmem B.rmem (by rw [B.lu,one_pow] : ‖B.left‖^2 = 1)
    (by rw [B.mu,one_pow]) (by rw [B.ru,one_pow]) B.lm B.rm B.lr
  change flexibility K B.mid ≤ 3/2 - 2*corr S h t + corr S (2*h) t/2
  have hp : 0 ≤ correction K B.left B.mid B.right := sq_nonneg _
  linarith only [hu,hp]

theorem adaptive {δ : ℝ} (h : ∃ᶠ t in atTop, ∃ h > 0, δ*h ≤ trial S t h) :
    δ ≤ S.edge := by
  by_contra! hfail
  obtain ⟨t,⟨h,hh,hl⟩,ht,hb⟩ := (h.and_eventually
    ((eventually_gt_atTop S.cut).and (S.mean_limit.eventually_lt_const hfail))).exists
  linarith only [hl,trial_upper S ht hh,mul_lt_mul_of_pos_left hb hh]

theorem uniform_collapse (hz : S.edge = 0) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in atTop, ∀ h > 0, trial S t h < ε*h := by
  filter_upwards [eventually_gt_atTop S.cut,S.mean_limit.eventually_lt_const (hz ▸ he : S.edge < ε)]
    with t ht hb
  intro h hh
  exact (trial_upper S ht hh).trans_lt (by rw [mul_comm ε]; exact mul_lt_mul_of_pos_left hb hh)

end YMMassGap.Feedback
