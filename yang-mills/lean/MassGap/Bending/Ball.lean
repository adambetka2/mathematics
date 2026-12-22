module

public import MassGap.Bending.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real Filter Topology
namespace YMMassGap.Bending

theorem Spectrum.moment_cont (S : Spectrum) {t : ℝ} (ht : S.cut < t) : ContinuousAt S.N t := by
  obtain ⟨a,ha,hat⟩ := exists_between ht
  refine continuousAt_of_dominated (F:=fun x E : ℝ => E*exp (-x*E))
    (Eventually.of_forall fun x => (show Continuous (fun E : ℝ => E*exp (-x*E)) by fun_prop).aestronglyMeasurable)
    ?_ (S.moment ha) (Eventually.of_forall fun _ => by fun_prop)
  filter_upwards [le_mem_nhds hat] with x hx
  filter_upwards [S.lower] with E hE
  have hp := S.nonneg.trans hE
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) hp

namespace Ball

variable (S : Spectrum) {b t v : ℝ}

def r (b t v : ℝ) : ℝ := √(t^2+b*t*(1-v^2))
def q (b t v : ℝ) : ℝ := 2*v^2*(5*v^2-3)*S.D (r b t v)
def a (b t v : ℝ) : ℝ := 2*b*(1-v^2)*v^4*(t/r b t v)*S.D (r b t v)
def primitive (b t v : ℝ) : ℝ := 2*(v^5-v^3)*S.D (r b t v)
def readout (b t : ℝ) : ℝ := (∫ v in (0:ℝ)..1, q S b t v)/(∫ v in (0:ℝ)..1, a S b t v)

theorem vsq (hv : v ∈ Icc (0:ℝ) 1) : 0 ≤ 1-v^2 :=
  sub_nonneg.mpr (pow_le_one₀ hv.1 hv.2)

theorem range (hb : 0 < b) (ht : 0 < t) (hv : v ∈ Icc (0:ℝ) 1) :
    t ≤ r b t v ∧ r b t v ≤ √(t^2+b*t) := by
  have hs := vsq hv
  unfold r
  constructor
  · exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (by positivity))
  · exact Real.sqrt_le_sqrt (by nlinarith only [mul_nonneg (mul_pos hb ht).le (sq_nonneg v)])

theorem dr (hb : 0 < b) (ht : 0 < t) (hv : v ∈ Icc (0:ℝ) 1) :
    HasDerivAt (r b t) (-(b*t*v)/r b t v) v := by
  have hu := vsq hv
  have hx : t^2+b*t*(1-v^2) ≠ 0 := by positivity
  have hd := ((((hasDerivAt_id' v).pow 2).const_sub 1).const_mul (b*t)).const_add (t^2)
  convert hd.sqrt hx using 1
  · rfl
  simp only [r,Pi.pow_apply]
  ring

theorem ibp (hb : 0 < b) (ht : S.cut < t) (hv : v ∈ Icc (0:ℝ) 1) :
    HasDerivAt (primitive S b t) (q S b t v - a S b t v*S.M (r b t v)) v := by
  have ht' := S.cut_nonneg.trans_lt ht
  have hc := ht.trans_le (range hb ht' hv).1
  have hd := (S.deriv hc).comp v (dr hb ht' hv)
  have he := ((((hasDerivAt_id' v).pow 5).sub ((hasDerivAt_id' v).pow 3)).const_mul 2).mul hd
  convert he using 1
  · rfl
  unfold q a
  rw [← S.mul_mean hc]
  simp only [Function.comp_apply,Pi.pow_apply,Pi.sub_apply]
  ring

theorem cont (hb : 0 < b) (ht : S.cut < t) :
    ContinuousOn (q S b t) (Icc 0 1) ∧ ContinuousOn (a S b t) (Icc 0 1) ∧
    ContinuousOn (fun v => a S b t v * S.M (r b t v)) (Icc 0 1) := by
  have ht' := S.cut_nonneg.trans_lt ht
  suffices hh : ∀ v ∈ Icc (0:ℝ) 1, ContinuousAt (q S b t) v ∧ ContinuousAt (a S b t) v ∧
      ContinuousAt (fun v => a S b t v * S.M (r b t v)) v from
    ⟨fun v hv => (hh v hv).1.continuousWithinAt,fun v hv => (hh v hv).2.1.continuousWithinAt,
      fun v hv => (hh v hv).2.2.continuousWithinAt⟩
  intro v hv
  have hc := ht.trans_le (range hb ht' hv).1
  have hn := (ht'.trans_le (range hb ht' hv).1).ne'
  have hr := (dr hb ht' hv).continuousAt
  have hd : ContinuousAt (fun u => S.D (r b t u)) v := (S.deriv hc).continuousAt.comp hr
  have ha : ContinuousAt (a S b t) v :=
    ContinuousAt.mul (ContinuousAt.mul (by fun_prop) (continuousAt_const.div hr hn)) hd
  refine ⟨ContinuousAt.mul (by fun_prop) hd,ha,ha.mul ?_⟩
  exact ((S.moment_cont hc).div (S.deriv hc).continuousAt (S.pos hc).ne').comp hr

theorem weight_nonneg (hb : 0 < b) (ht : S.cut < t) (hv : v ∈ Icc (0:ℝ) 1) :
    0 ≤ a S b t v := by
  have hp := S.cut_nonneg.trans_lt ht
  have hr := (range hb hp hv).1
  have hd := S.pos (ht.trans_le hr)
  have hv' := vsq hv
  have h₀ := hp.trans_le hr
  unfold a
  positivity

theorem weight_pos (hb : 0 < b) (ht : S.cut < t) :
    0 < ∫ v in (0:ℝ)..1, a S b t v := by
  refine intervalIntegral.integral_pos zero_lt_one (cont S hb ht).2.1
    (fun _ hv => weight_nonneg S hb ht ⟨hv.1.le,hv.2⟩) ⟨1/2, by norm_num,?_⟩
  have hp := S.cut_nonneg.trans_lt ht
  have hr := (range (v:=1/2) hb hp (by norm_num)).1
  have hd := S.pos (ht.trans_le hr)
  have h₀ := hp.trans_le hr
  unfold a
  have h₁ : (0:ℝ) < 1-(1/2)^2 := by norm_num
  positivity

theorem average (hb : 0 < b) (ht : S.cut < t) :
    (∫ v in (0:ℝ)..1, q S b t v) =
    ∫ v in (0:ℝ)..1, a S b t v*S.M (r b t v) := by
  obtain ⟨hq,_,hm⟩ := cont S hb ht
  rw [← uIcc_of_le zero_le_one] at hq hm
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=primitive S b t) (f':=fun v => q S b t v-a S b t v*S.M (r b t v))
    (fun _ hv => ibp S hb ht (by rwa [uIcc_of_le zero_le_one] at hv))
    (hq.sub hm).intervalIntegrable
  rw [intervalIntegral.integral_sub hq.intervalIntegrable hm.intervalIntegrable] at hi
  exact sub_eq_zero.mp (by simpa [primitive] using hi)

theorem squeeze (hb : 0 < b) (ht : S.cut < t) :
    S.M (√(t^2+b*t)) ≤ readout S b t ∧ readout S b t ≤ S.M t := by
  have ht' := S.cut_nonneg.trans_lt ht
  obtain ⟨_,ha,hm⟩ := cont S hb ht
  rw [← uIcc_of_le zero_le_one] at ha hm
  rw [readout,average S hb ht,le_div_iff₀ (weight_pos S hb ht),
    div_le_iff₀ (weight_pos S hb ht),← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  constructor
  · apply intervalIntegral.integral_mono_on zero_le_one
      (ha.const_mul _).intervalIntegrable hm.intervalIntegrable
    intro v hv
    have hr := range hb ht' hv
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (S.mean_anti (ht.trans_le hr.1) hr.2) (weight_nonneg S hb ht hv)
  · apply intervalIntegral.integral_mono_on zero_le_one
      hm.intervalIntegrable (ha.const_mul _).intervalIntegrable
    intro v hv
    rw [mul_comm (S.M t)]
    exact mul_le_mul_of_nonneg_left (S.mean_anti ht (range hb ht' hv).1) (weight_nonneg S hb ht hv)

theorem edge_le (hb : 0 < b) (ht : S.cut < t) : S.edge ≤ readout S b t := by
  have ht' := S.cut_nonneg.trans_lt ht
  have hu : t ≤ √(t^2+b*t) := Real.le_sqrt_of_sq_le (by nlinarith)
  exact (S.le_mean (ht.trans_le hu)).trans (squeeze S hb ht).1

theorem limit {B : ℝ → ℝ} (hb : ∀ᶠ t in atTop, 0 < B t) :
    Tendsto (fun t => readout S (B t) t) atTop (𝓝 S.edge) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds S.mean_limit ?_ ?_
  · filter_upwards [hb,eventually_gt_atTop S.cut] with _ hp ht using edge_le S hp ht
  · filter_upwards [hb,eventually_gt_atTop S.cut] with _ hp ht using (squeeze S hp ht).2

end Ball
end YMMassGap.Bending
