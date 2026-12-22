module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Real Filter Topology
namespace YMMassGap.Bending

structure Spectrum where
  μ : Measure ℝ
  edge : ℝ
  cut : ℝ
  cut_nonneg : 0 ≤ cut
  nonneg : 0 ≤ edge
  lower : ∀ᵐ E ∂μ, edge ≤ E
  thick : ∀ B, edge < B → 0 < μ (Iic B)
  finite : ∀ t, cut < t → Integrable (fun E => exp (-t*E)) μ

namespace Spectrum
variable (S : Spectrum) {t s B : ℝ}

def D (t : ℝ) : ℝ := ∫ E, exp (-t*E) ∂S.μ
def N (t : ℝ) : ℝ := ∫ E, E*exp (-t*E) ∂S.μ
def M (t : ℝ) : ℝ := S.N t / S.D t

theorem floor (hB : S.edge < B) :
    ∃ c : ℝ, 0 < c ∧ ∀ t, S.cut+1 ≤ t → c*exp (-t*B) ≤ S.D t := by
  let a := S.cut+1
  have ha : S.cut < a := by unfold a;linarith
  refine ⟨∫ E in Iic B, exp (-a*E) ∂S.μ,?_,?_⟩
  · rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun _ => (exp_pos _).le) (S.finite _ ha).integrableOn]
    exact (S.thick _ hB).trans_le (measure_mono fun x hx => ⟨(exp_pos _).ne',hx⟩)
  · intro t ht
    have h₀ : a ≤ t := ht
    have hi := S.finite t (ha.trans_le h₀)
    rw [← integral_mul_const]
    refine le_trans ?_ (setIntegral_le_integral (s:=Iic B) hi
      (Eventually.of_forall fun _ => (exp_pos _).le))
    refine setIntegral_mono_on ((S.finite _ ha).integrableOn.mul_const _)
      hi.integrableOn measurableSet_Iic ?_
    intro E hE
    rw [← exp_add,exp_le_exp]
    have hEB : E ≤ B := hE
    nlinarith only [mul_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr hEB),
      mul_nonneg (S.cut_nonneg.trans ha.le) (S.nonneg.trans hB.le)]

theorem pos (ht : S.cut < t) : 0 < S.D t := by
  unfold D
  rw [integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun _ => (exp_pos _).le) (S.finite _ ht)]
  exact (S.thick (S.edge+1) (by linarith)).trans_le
    (measure_mono fun _ _ => (exp_pos _).ne')

theorem shifted_upper (ht : S.cut < t) (hs : t ≤ s) :
    S.D s ≤ S.D t * exp ((t-s)*S.edge) := by
  unfold D
  rw [← integral_mul_const]
  refine integral_mono_ae (S.finite s (ht.trans_le hs)) ((S.finite t ht).mul_const _) ?_
  filter_upwards [S.lower] with E hE
  simp only [← exp_add,exp_le_exp]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hE)]

theorem moment_deriv (ht : S.cut < t) :
    Integrable (fun E => E*exp (-t*E)) S.μ ∧ HasDerivAt S.D (-S.N t) t := by
  obtain ⟨a,ha,hat⟩ := exists_between ht
  let b := (t-a)/2
  have hb : 0 < b := by unfold b;linarith
  let F := fun t E : ℝ => exp (-t*E)
  let G := fun t E : ℝ => -(E*exp (-t*E))
  have hi := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=S.μ) (F:=F) (F':=G) (Ioi_mem_nhds (show a+b < t by unfold b;linarith))
    (Eventually.of_forall fun x => (show Continuous (F x) by unfold F;fun_prop).aestronglyMeasurable)
    (S.finite t ht) (show Continuous (G t) by unfold G;fun_prop).aestronglyMeasurable
    (bound:=fun E => exp (-a*E)/b) (by
      filter_upwards [S.lower] with E hE
      intro x hx
      have h₀ := S.nonneg.trans hE
      have hx' : a+b < x := hx
      rw [show G x E = -(E*exp (-x*E)) from rfl,norm_neg,Real.norm_of_nonneg (by positivity),
        le_div_iff₀ hb, mul_right_comm]
      calc
        _ ≤ exp (b*E)*exp (-x*E) := mul_le_mul_of_nonneg_right
          (by linarith only [add_one_le_exp (b*E)]) (exp_pos _).le
        _ ≤ _ := by rw [← exp_add,exp_le_exp];nlinarith)
    ((S.finite a ha).div_const b) (Eventually.of_forall fun E x _ => by
      have hu := (((hasDerivAt_id' x).neg.mul_const E).exp)
      simpa [F,G,mul_comm] using hu)
  exact ⟨by simpa [G] using hi.1.neg, by simpa only [D,N,F,G,integral_neg] using! hi.2⟩

theorem moment (ht : S.cut < t) : Integrable (fun E => E*exp (-t*E)) S.μ := (S.moment_deriv ht).1

theorem deriv (ht : S.cut < t) : HasDerivAt S.D (-S.N t) t := (S.moment_deriv ht).2

theorem le_mean (ht : S.cut < t) : S.edge ≤ S.M t := by
  rw [M,le_div_iff₀ (S.pos ht),D,N,← integral_const_mul]
  refine integral_mono_ae ((S.finite t ht).const_mul _) (S.moment ht) ?_
  filter_upwards [S.lower] with E hE
  exact mul_le_mul_of_nonneg_right hE (exp_pos _).le

theorem mul_mean (ht : S.cut < t) : S.M t*S.D t = S.N t :=
  div_mul_cancel₀ _ (S.pos ht).ne'

theorem tangent (ht : S.cut < t) (hs : S.cut < s) :
    log (S.D t)+(t-s)*S.M t ≤ log (S.D s) := by
  let v := (t-s)*S.M t
  have ha := (S.finite t ht).const_mul (1-v)
  have hb := (S.moment ht).const_mul (t-s)
  have h : (1-v)*S.D t + (t-s)*S.N t ≤ S.D s*exp (-v) := by
    unfold D N
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ha hb, ← integral_mul_const]
    refine integral_mono (ha.add hb) ((S.finite s hs).mul_const _) ?_
    intro E
    calc
      _ = ((t-s)*E-v+1)*exp (-t*E) := by dsimp only; ring
      _ ≤ exp ((t-s)*E-v)*exp (-t*E) :=
        mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le
      _ = _ := by dsimp only;rw [← exp_add,← exp_add];congr 1;ring
  have h₁ : S.D t ≤ S.D s*exp (-v) := by
    refine le_trans (le_of_eq ?_) h
    rw [← S.mul_mean ht]
    unfold v
    ring
  have h₂ := log_le_log (S.pos ht) h₁
  rw [log_mul (S.pos hs).ne' (exp_pos _).ne',log_exp] at h₂
  unfold v at h₂
  linarith

theorem mean_anti (ht : S.cut < t) (hst : t ≤ s) : S.M s ≤ S.M t := by
  rcases hst.eq_or_lt with he|hl
  · rw [he]
  have hs := ht.trans hl
  by_contra! h
  nlinarith only [S.tangent ht hs,S.tangent hs ht,
    mul_pos (sub_pos.mpr hl) (sub_pos.mpr h)]

theorem mean_limit : Tendsto S.M atTop (𝓝 S.edge) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [eventually_gt_atTop S.cut] with t ht using ha.trans_le (S.le_mean ht)
  · intro a ha
    obtain ⟨b,hb,hba⟩ := exists_between ha
    obtain ⟨c,hc,hl⟩ := S.floor hb
    let u := S.cut+1
    have hu : S.cut < u := by unfold u;linarith
    have hpos := sub_pos.mpr hba
    filter_upwards [eventually_gt_atTop u,
      eventually_gt_atTop ((log (S.D u)-log c+u*a)/(a-b))] with t ht hT
    have hd := log_le_log (mul_pos hc (exp_pos _)) (hl t ht.le)
    rw [log_mul hc.ne' (exp_pos _).ne',log_exp] at hd
    by_contra! h
    linarith only [hd, S.tangent (hu.trans ht) hu, (div_lt_iff₀ hpos).mp hT,
      mul_nonneg (sub_nonneg.mpr ht.le) (sub_nonneg.mpr h)]

theorem shifted_lower (ht : S.cut < t) (hs : t ≤ s) :
    S.D t * exp ((t-s)*S.M t) ≤ S.D s := by
  have h := Real.exp_le_exp.mpr (S.tangent ht (ht.trans_le hs))
  rwa [exp_add,exp_log (S.pos ht),exp_log (S.pos (ht.trans_le hs))] at h

theorem moving_ratio {r : ℝ → ℝ} {a : ℝ} (he : ∀ᶠ t in atTop, t ≤ r t)
    (hr : Tendsto (fun t => r t - t) atTop (𝓝 a)) :
    Tendsto (fun t => S.D (r t)/S.D t) atTop (𝓝 (exp (-a*S.edge))) := by
  have ht : Tendsto (fun t => t-r t) atTop (𝓝 (-a)) := by simpa using hr.neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (ht.mul S.mean_limit).rexp (ht.mul_const S.edge).rexp ?_ ?_
  · filter_upwards [he,eventually_gt_atTop S.cut] with t h ht
    rw [le_div_iff₀ (S.pos ht),mul_comm]
    exact S.shifted_lower ht h
  · filter_upwards [he,eventually_gt_atTop S.cut] with t h ht
    rw [div_le_iff₀ (S.pos ht),mul_comm]
    exact S.shifted_upper ht h

end Spectrum
end YMMassGap.Bending
