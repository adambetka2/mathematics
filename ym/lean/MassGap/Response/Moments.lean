module

public import MassGap.Response.Ward

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real Filter Topology YMMassGap.Bending
namespace YMMassGap.Response

variable (S : Spectrum) {t s : ℝ}

def second (t : ℝ) : ℝ := ∫ E, E*(E*exp (-t*E)) ∂S.μ

theorem second_deriv (ht : S.cut < t) :
    Integrable (fun E => E*(E*exp (-t*E))) S.μ ∧ HasDerivAt S.N (-second S t) t := by
  obtain ⟨a,ha,hat⟩ := exists_between ht
  let b := (t-a)/2
  have hb : 0 < b := by unfold b; linarith
  let F := fun t E : ℝ => E*exp (-t*E)
  let G := fun t E : ℝ => -(E*(E*exp (-t*E)))
  have hi := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=S.μ) (F:=F) (F':=G) (Ioi_mem_nhds (show a+b < t by unfold b;linarith))
    (Eventually.of_forall fun x => (show Continuous (F x) by unfold F;fun_prop).aestronglyMeasurable)
    (S.moment ht) (show Continuous (G t) by unfold G;fun_prop).aestronglyMeasurable
    (bound:=fun E => E*exp (-a*E)/b) (by
      filter_upwards [S.lower] with E hE
      intro x hx
      have h₀ := S.nonneg.trans hE
      have hx' : a+b < x := hx
      rw [show G x E = -(E*(E*exp (-x*E))) from rfl,norm_neg,
        Real.norm_of_nonneg (by positivity),le_div_iff₀ hb,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ h₀
      rw [mul_right_comm]
      calc
        _ ≤ exp (b*E)*exp (-x*E) := mul_le_mul_of_nonneg_right
          (by linarith only [add_one_le_exp (b*E)]) (exp_pos _).le
        _ ≤ _ := by rw [← exp_add,exp_le_exp];nlinarith)
    ((S.moment ha).div_const b) (Eventually.of_forall fun E x _ => by
      have hu := ((((hasDerivAt_id' x).neg.mul_const E).exp).const_mul E)
      simpa [F,G,mul_comm,mul_left_comm,mul_assoc] using hu)
  exact ⟨by simpa [G] using hi.1.neg, by simpa only [Spectrum.N,second,F,G,integral_neg] using! hi.2⟩

theorem second_anti (ht : S.cut < t) (hs : t ≤ s) : second S s ≤ second S t := by
  unfold second
  refine integral_mono_ae (second_deriv S (ht.trans_le hs)).1 (second_deriv S ht).1 ?_
  filter_upwards [S.lower] with E hE
  have hp := S.nonneg.trans hE
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (by nlinarith)) hp) hp

theorem squeeze_second (ht : S.cut < t-1) :
    S.edge*S.N t ≤ second S t ∧
    second S t ≤ S.edge*S.N t + (exp (-S.edge)*S.N (t-1)-S.N t) := by
  have hp : S.cut < t := by linarith
  have hi := (second_deriv S hp).1
  unfold second Spectrum.N
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_sub ((S.moment ht).const_mul _) (S.moment hp),
    ← integral_add ((S.moment hp).const_mul _)
      (show Integrable (fun E => exp (-S.edge)*(E*exp (-(t-1)*E))-E*exp (-t*E)) S.μ from
        ((S.moment ht).const_mul _).sub (S.moment hp))]
  constructor
  · apply integral_mono_ae ((S.moment hp).const_mul _) hi
    filter_upwards [S.lower] with E hE
    exact mul_le_mul_of_nonneg_right hE (mul_nonneg (S.nonneg.trans hE) (exp_pos _).le)
  · have hj : Integrable (fun E => exp (-S.edge)*(E*exp (-(t-1)*E))-E*exp (-t*E)) S.μ :=
      ((S.moment ht).const_mul _).sub (S.moment hp)
    apply integral_mono_ae hi (((S.moment hp).const_mul S.edge).add hj)
    filter_upwards [S.lower] with E hE
    have hu := mul_le_mul_of_nonneg_right (add_one_le_exp (E-S.edge))
      (mul_nonneg (S.nonneg.trans hE) (exp_pos (-t*E)).le)
    have he : exp (E-S.edge) * exp (-t*E) = exp (-S.edge)*exp (-(t-1)*E) := by
      rw [← exp_add,← exp_add]; congr 1; ring
    simp only [Pi.add_apply]
    linarith only [hu,congrArg (fun z => z*E) he]

theorem second_limit :
    Tendsto (fun t => second S t / S.D t) atTop (𝓝 (S.edge^2)) := by
  have hback : Tendsto (fun t : ℝ => t-1) atTop atTop := by
    simpa only [sub_eq_add_neg,id_eq] using (tendsto_atTop_add_const_right atTop (-1:ℝ) tendsto_id)
  have hr := ((Feedback.corr_limit S (show (0:ℝ) ≤ 1 by norm_num)).comp hback).inv₀ (exp_pos _).ne'
  simp only [Function.comp_def,Feedback.corr,sub_add_cancel,inv_div,neg_mul,one_mul] at hr
  have ha := S.mean_limit.const_mul S.edge
  have hb := ha.add ((((S.mean_limit.comp hback).mul hr).const_mul (exp (-S.edge))).sub S.mean_limit)
  rw [show S.edge*S.edge + (exp (-S.edge)*(S.edge*(exp (-S.edge))⁻¹)-S.edge) =
    S.edge^2 by field_simp; ring] at hb
  rw [← sq] at ha
  have hh : ∀ᶠ t in atTop, S.cut < t-1 := hback.eventually (eventually_gt_atTop S.cut)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ha hb
  · filter_upwards [hh] with t ht
    have hp := S.pos (show S.cut < t by linarith)
    rw [Spectrum.M,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (squeeze_second S ht).1 hp.le
  · filter_upwards [hh] with t ht
    have hp := S.pos (show S.cut < t by linarith)
    have hq := S.pos ht
    have hu := div_le_div_of_nonneg_right (squeeze_second S ht).2 hp.le
    refine hu.trans (le_of_eq ?_)
    simp only [Function.comp_def,Spectrum.M]
    field_simp

end YMMassGap.Response
