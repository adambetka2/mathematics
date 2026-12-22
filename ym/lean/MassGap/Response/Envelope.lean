module

public import MassGap.Response.Bridge

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Real Filter Topology YMMassGap.Bending
namespace YMMassGap.Response

variable {S : Spectrum} {X : ℝ → ℝ} (W : Stress S X) {t h p : ℝ}

def Stress.endpoint (h t : ℝ) :=
  h^2*(5/3*X (Square.r t (4*h*t))+W.shear (Square.r t (4*h*t)))/(t^2*S.D t)

theorem endpoint_bound (hh : 0 < h) (ht : S.cut < t) :
    traceSignal S X h t ≤ W.endpoint h t := by
  have hp := S.cut_nonneg.trans_lt ht
  have hd := S.pos ht
  have hy := W.spin _ (ht.trans_le (Square.near (u:=4*h*t) (by positivity)))
  unfold traceSignal Stress.endpoint
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [mul_nonneg (sq_nonneg h) hy]

theorem endpoint_limit (hh : 0 < h) :
    Tendsto (W.endpoint h) atTop (𝓝 ((h*S.edge/exp (h*S.edge))^2)) := by
  have hr : Tendsto (fun t => Square.r t (4*h*t)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht using Square.near (by positivity)
  have hz : Tendsto (fun t : ℝ => 4*h/t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have he := (((stress_limit W).comp hr).mul (hz.const_add 1)).mul
    (Square.width S (b:=4*h) (by positivity))
  have ee : -(4*h/2)*S.edge = -(h*S.edge+h*S.edge) := by ring
  have ha := he.const_mul (h^2)
  rw [ee,exp_neg,exp_add] at ha
  have hs : h^2*(S.edge^2*(1+0)*(exp (h*S.edge)*exp (h*S.edge))⁻¹) =
      (h*S.edge/exp (h*S.edge))^2 := by ring
  rw [hs] at ha
  refine ha.congr' ?_
  filter_upwards [eventually_gt_atTop S.cut] with t ht
  have hp := S.cut_nonneg.trans_lt ht
  have hr' := ht.trans_le (Square.near (u:=4*h*t) (by positivity))
  have hd := S.pos hr'
  have hg := S.cut_nonneg.trans_lt hr'
  have ht' := S.pos ht
  dsimp only [Function.comp_def,Stress.total,Stress.endpoint]
  have hr2 : Square.r t (4*h*t)^2 = t^2+4*h*t := sq_sqrt (by positivity)
  rw [mul_comm (4:ℝ) h] at hd hg hr2 ⊢
  field_simp
  rw [hr2]
  ring

include W
theorem trace_envelope (hh : 0 < h)
    (hs : ∃ᶠ t in atTop, p ≤ traceSignal S X h t) :
    p ≤ (h*S.edge/exp (h*S.edge))^2 :=
  ge_of_tendsto_of_frequently (endpoint_limit W hh)
    ((hs.and_eventually (eventually_gt_atTop S.cut)).mono
      fun _ he => he.1.trans (endpoint_bound W hh he.2))

theorem rational_detector (hh : 0 < h) (hp : 0 < p) (hu : p < 1)
    (hs : ∃ᶠ t in atTop, p ≤ traceSignal S X h t) :
    √p/(h*(1-√p)) ≤ S.edge := by
  have h₀ := mul_nonneg hh.le S.nonneg
  have h₁ := Real.sqrt_le_sqrt (trace_envelope W hh hs)
  rw [Real.sqrt_sq (div_nonneg h₀ (exp_pos _).le),le_div_iff₀ (exp_pos _)] at h₁
  have hr := Real.sqrt_lt_sqrt hp.le hu
  rw [Real.sqrt_one] at hr
  rw [div_le_iff₀ (mul_pos hh (sub_pos.mpr hr))]
  linarith only [h₁,mul_le_mul_of_nonneg_left (add_one_le_exp (h*S.edge)) (Real.sqrt_nonneg p)]

theorem scalar_cap (hh : 0 < h) (hs : ∃ᶠ t in atTop, p ≤ traceSignal S X h t) :
    p ≤ (1/exp 1)^2 := by
  apply (trace_envelope W hh hs).trans
  apply pow_le_pow_left₀ (div_nonneg (mul_nonneg hh.le S.nonneg) (exp_pos _).le)
  rw [div_le_div_iff₀ (exp_pos _) (exp_pos _),one_mul]
  have he := add_one_le_exp (h*S.edge-1)
  have hh' := mul_le_mul_of_nonneg_right he (exp_pos 1).le
  rw [← exp_add,sub_add_cancel] at hh'
  exact hh'

theorem sector_floor {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Nontrivial V] {m : ℝ} (hh : 0 < h) (hp : 0 < p) (hu : p < 1)
    (hs : ∃ᶠ t in atTop, p ≤ traceSignal S X h t)
    (packets : Descent.Completion.HasPackets V m S.edge) :
    √p/(2*h*(1-√p)) ≤ m := by
  rw [mul_assoc, mul_comm 2, ← div_div]
  linarith only [rational_detector W hh hp hu hs,Descent.Completion.threshold packets]

end YMMassGap.Response
