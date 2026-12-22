module

public import MassGap.Bending.Ball
public import MassGap.Bending.Ward

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real Filter Topology
namespace YMMassGap.Bending

namespace Spectrum
variable (S : Spectrum) {t s : ℝ}

def Excited : Prop := ∀ᵐ E ∂S.μ, 0 < E

theorem moment_pos (hx : S.Excited) (ht : S.cut < t) : 0 < S.N t := by
  unfold N
  rw [integral_pos_iff_support_of_nonneg_ae (by
    filter_upwards [S.lower] with E hE using mul_nonneg (S.nonneg.trans hE) (exp_pos _).le) (S.moment ht)]
  apply (S.thick (S.edge+1) (by linarith)).trans_le
  apply measure_mono_ae
  filter_upwards [hx] with E hE
  exact fun _ => (mul_pos hE (exp_pos _)).ne'

theorem moment_anti (ht : S.cut < t) (hst : t ≤ s) : S.N s ≤ S.N t := by
  refine integral_mono_ae (S.moment (ht.trans_le hst)) (S.moment ht) ?_
  filter_upwards [S.lower] with E hE
  have hp := S.nonneg.trans hE
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) hp

theorem decay (hx : S.Excited) : Tendsto S.D atTop (𝓝 0) := by
  let a := S.cut+1
  have ha : S.cut < a := by unfold a;linarith
  have hlim : Tendsto S.D atTop (𝓝 (∫ _ : ℝ, (0:ℝ) ∂S.μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (F:=fun t E : ℝ => exp (-t*E)) (fun E => exp (-a*E))
      (Eventually.of_forall fun x => (show Continuous (fun E => exp (-x*E)) by fun_prop).aestronglyMeasurable)
      ?_ (S.finite _ ha) ?_
    · filter_upwards [eventually_ge_atTop a] with t ht
      filter_upwards [hx] with E hE
      rw [Real.norm_of_nonneg (exp_pos _).le,exp_le_exp]
      nlinarith
    · filter_upwards [hx] with E hE
      simpa only [Function.comp_def, id_eq,neg_mul] using
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hE)
  simpa only [integral_zero] using hlim

end Spectrum

namespace Square
variable (S : Spectrum) {t u b : ℝ}

def r (t u : ℝ) : ℝ := √(t^2+u)

def contrast (t u : ℝ) : ℝ :=
  (S.D t-2*S.D (r t u)+S.D (r t (2*u))) / S.D t

theorem near (hu : 0 ≤ u) : t ≤ r t u :=
  le_sqrt_of_sq_le (le_add_of_nonneg_right hu)

theorem dr (ht : 0 < t) (hu : 0 ≤ u) :
    HasDerivAt (r t) (1/(2*r t u)) u := by
  exact (((hasDerivAt_id' u).const_add (t^2)).sqrt (by dsimp;positivity))

theorem radial_deriv (ht : S.cut < t) (hu : 0 ≤ u) :
    HasDerivAt (fun x => S.D (r t x)) (-S.N (r t u)*(1/(2*r t u))) u :=
  (S.deriv (ht.trans_le (near hu))).comp u (dr (S.cut_nonneg.trans_lt ht) hu)

theorem deriv (ht : S.cut < t) (hu : 0 ≤ u) :
    HasDerivAt (contrast S t)
      ((S.N (r t u)/r t u-S.N (r t (2*u))/r t (2*u))/S.D t) u := by
  have h := (radial_deriv S ht (show 0 ≤ 2*u by positivity)).comp u
    ((hasDerivAt_id' u).const_mul 2)
  have he := ((((radial_deriv S ht hu).const_mul 2).const_sub (S.D t)).add h).div_const (S.D t)
  convert he using 1
  · rfl
  · ring

theorem continuous (ht : S.cut < t) : ContinuousOn (contrast S t) (Ici 0) :=
  fun _ hu => (deriv S ht hu).continuousAt.continuousWithinAt

theorem strict (hx : S.Excited) (ht : S.cut < t) :
    StrictMonoOn (contrast S t) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) (continuous S ht) ?_
  rw [interior_Ici]
  intro u hu
  have hp : 0 < u := hu
  have h₁ := (near (t:=t) hp.le)
  have h₂ : r t u < r t (2*u) := sqrt_lt_sqrt (by positivity) (by linarith)
  have h₃ := S.cut_nonneg.trans_lt (ht.trans_le h₁)
  rw [(deriv S ht hp.le).deriv]
  refine div_pos (sub_pos.mpr ?_) (S.pos ht)
  rw [div_lt_div_iff₀ (h₃.trans h₂) h₃]
  exact (mul_le_mul_of_nonneg_right (S.moment_anti (ht.trans_le h₁) h₂.le) h₃.le).trans_lt
    (mul_lt_mul_of_pos_left h₂ (S.moment_pos hx (ht.trans_le h₁)))

theorem zero (ht : S.cut < t) : contrast S t 0 = 0 := by
  simp only [contrast,r,mul_zero,add_zero,sqrt_sq (S.cut_nonneg.trans ht.le)]
  ring

theorem saturation (hx : S.Excited) (ht : S.cut < t) :
    Tendsto (contrast S t) atTop (𝓝 1) := by
  have hh : Tendsto (r t) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ (t^2) tendsto_id)
  have h₁ := (S.decay hx).comp hh
  have h₂ := h₁.comp (tendsto_id.const_mul_atTop (show (0:ℝ)<2 by norm_num))
  have h₃ := ((tendsto_const_nhds (x:=S.D t) |>.sub (h₁.const_mul 2)).add h₂).div_const (S.D t)
  simpa only [mul_zero,sub_zero,add_zero,div_self (S.pos ht).ne'] using! h₃

theorem unique_side (hx : S.Excited) (ht : S.cut < t) {p : ℝ} (hp : 0 < p) (hu : p < 1) :
    ∃! u, 0 < u ∧ contrast S t u = p := by
  obtain ⟨R,hR,hr⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((saturation S hx ht).eventually (lt_mem_nhds hu))).exists
  obtain ⟨u,hU,he⟩ := intermediate_value_Icc hR.le
    ((continuous S ht).mono Icc_subset_Ici_self) (show p ∈ Icc _ _ from
      ⟨by rw [zero S ht];exact hp.le,hr.le⟩)
  have up : 0 < u := hU.1.lt_of_ne (by intro h;rw [← h,zero S ht] at he;linarith)
  refine ⟨u,⟨up,he⟩,fun v hv => (strict S hx ht).injOn (show 0 ≤ v from hv.1.le) up.le ?_⟩
  exact hv.2.trans he.symm

theorem offset (hb : 0 ≤ b) :
    Tendsto (fun t => r t (b*t)-t) atTop (𝓝 (b/2)) := by
  have h₀ : Tendsto (fun t : ℝ => b/t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h₁ := tendsto_const_nhds (x:=b) |>.div (((h₀.const_add 1).sqrt).add_const 1)
    (by norm_num)
  simp only [add_zero,sqrt_one,one_add_one_eq_two] at h₁
  refine h₁.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have hr : r t (b*t)/t = √(1+b/t) := by
    unfold r
    rw [show 1+b/t = (t^2+b*t)/t^2 by field_simp,
      Real.sqrt_div (by positivity),sqrt_sq ht.le]
  have hR : 0 < r t (b*t) := ht.trans_le (near (by positivity))
  dsimp only [Pi.div_apply]
  rw [← hr,div_eq_iff (by positivity : r t (b*t)/t+1 ≠ 0)]
  have he : (r t (b*t))^2 = t^2+b*t := Real.sq_sqrt (by positivity)
  field_simp
  linarith

theorem width (hb : 0 ≤ b) :
    Tendsto (fun t => S.D (r t (b*t))/S.D t) atTop (𝓝 (exp (-(b/2)*S.edge))) := by
  refine S.moving_ratio ?_ (offset hb)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht using near (mul_nonneg hb ht)

def response (x : ℝ) : ℝ := (1-exp (-(x/2)))^2

theorem calibration (hb : 0 ≤ b) :
    Tendsto (fun t => contrast S t (b*t)) atTop (𝓝 (response (b*S.edge))) := by
  have hh := ((tendsto_const_nhds (x:=(1:ℝ))).sub ((width S hb).const_mul 2)).add
    (width S (show 0 ≤ 2*b by positivity))
  rw [show 1-2*exp (-(b/2)*S.edge)+exp (-(2*b/2)*S.edge) = response (b*S.edge) by
    unfold response
    rw [show -(2*b/2)*S.edge = -(b*S.edge/2)+ -(b*S.edge/2) by ring,exp_add,
      show -(b/2)*S.edge = -(b*S.edge/2) by ring]
    ring] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop S.cut] with t ht
  have hd := (S.pos ht).ne'
  rw [contrast, mul_assoc (2:ℝ) b t]
  field_simp

theorem response_strict : StrictMonoOn response (Ici 0) := by
  intro u hu v _ huv
  have hu' : 0 ≤ u := hu
  have hl : exp (-(v/2)) < exp (-(u/2)) := exp_lt_exp.mpr (by linarith)
  have he : exp (-(u/2)) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  unfold response
  nlinarith only [hl,he]

def scale (p : ℝ) : ℝ := -2*log (1-√p)

theorem scale_pos {p : ℝ} (hp : 0 < p) (hu : p < 1) : 0 < scale p := by
  have hl : 0 < √p := sqrt_pos.mpr hp
  have hh : √p < 1 := (Real.sqrt_lt hp.le zero_le_one).mpr (by simpa)
  unfold scale
  linarith only [log_neg (show 0 < 1-√p by linarith) (by linarith)]

theorem calibrated {p : ℝ} (hp : 0 < p) (hu : p < 1) : response (scale p) = p := by
  have hh : √p < 1 := (Real.sqrt_lt hp.le zero_le_one).mpr (by simpa)
  unfold response scale
  rw [show -(-2*log (1-√p)/2) = log (1-√p) by ring,exp_log (by linarith),
    sub_sub_cancel,sq_sqrt hp.le]

theorem certificate {m p : ℝ} (hm : 0 ≤ m) (hw : Ward.Packets m S.edge)
    (hb : 0 < b) (hp : 0 < p) (hu : p < 1)
    (hs : ∃ᶠ t in atTop, p ≤ contrast S t (b*t)) :
    -log (1-√p)/b ≤ m := by
  have hh := ge_of_tendsto_of_frequently (calibration S hb.le) hs
  have he : scale p ≤ b*S.edge := by
    by_contra! h
    have hl := response_strict (show 0 ≤ b*S.edge from mul_nonneg hb.le S.nonneg)
      (scale_pos hp hu).le h
    rw [calibrated hp hu] at hl
    exact hl.not_ge hh
  rw [div_le_iff₀ hb]
  unfold scale at he
  linarith only [he,mul_le_mul_of_nonneg_left (Ward.threshold hm hw) hb.le]

theorem inverse {P : ℝ → ℝ → ℝ} {F U : ℝ → ℝ} {p a Γ : ℝ}
    (hΓ : 0 ≤ Γ) (ha : 0 < a) (hF : StrictMonoOn F (Ici 0)) (hc : F a = p)
    (hp : ∀ b : ℝ, 0 < b → Tendsto (fun t => P t (b*t)) atTop (𝓝 (F (b*Γ))))
    (hm : ∀ᶠ t in atTop, MonotoneOn (P t) (Ici 0))
    (hu : ∀ᶠ t in atTop, 0 < U t ∧ P t (U t) = p) :
    Tendsto (fun t => t/U t) atTop (𝓝 (Γ/a)) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    by_cases h : x ≤ 0
    · filter_upwards [hu,eventually_gt_atTop (0:ℝ)] with t ht ht₀ using h.trans_lt (div_pos ht₀ ht.1)
    have h₀ := lt_of_not_ge h
    have hl : p < F (x⁻¹*Γ) := by
      rw [← hc]
      refine hF ha.le (show 0 ≤ x⁻¹*Γ by positivity) ?_
      rw [lt_inv_mul_iff₀ h₀]
      exact (lt_div_iff₀ ha).mp hx
    filter_upwards [hu,hm,eventually_gt_atTop (0:ℝ),
      (hp x⁻¹ (by positivity)).eventually (lt_mem_nhds hl)] with t ht hpm ht₀ htl
    have hh : U t < x⁻¹*t := by
      by_contra! hle
      exact htl.not_ge ((hpm (show 0 ≤ x⁻¹*t by positivity) ht.1.le hle).trans_eq ht.2)
    rwa [lt_div_iff₀ ht.1, ← lt_inv_mul_iff₀ h₀]
  · intro x hx
    have h₀ := (div_nonneg hΓ ha.le).trans_lt hx
    have hl : F (x⁻¹*Γ) < p := by
      rw [← hc]
      refine hF (show 0 ≤ x⁻¹*Γ by positivity) ha.le ?_
      rw [inv_mul_lt_iff₀ h₀]
      exact (div_lt_iff₀ ha).mp hx
    filter_upwards [hu,hm,eventually_gt_atTop (0:ℝ),
      (hp x⁻¹ (by positivity)).eventually (gt_mem_nhds hl)] with t ht hpm ht₀ htl
    have hh : x⁻¹*t < U t := by
      by_contra! hle
      exact htl.not_ge (ht.2.symm.trans_le (hpm ht.1.le (show 0 ≤ x⁻¹*t by positivity) hle))
    rwa [div_lt_iff₀ ht.1, ← inv_mul_lt_iff₀ h₀]

theorem radius {U : ℝ → ℝ} (hx : S.Excited) {p : ℝ} (hp : 0 < p) (hu : p < 1)
    (hU : ∀ᶠ t in atTop, 0 < U t ∧ contrast S t (U t) = p) :
    Tendsto (fun t => t/U t) atTop (𝓝 (S.edge/scale p)) := by
  refine inverse S.nonneg (scale_pos hp hu) response_strict (calibrated hp hu)
    (fun _ hb => calibration S hb.le) ?_ hU
  filter_upwards [eventually_gt_atTop S.cut] with _ ht using (strict S hx ht).monotoneOn

end Square
end YMMassGap.Bending
