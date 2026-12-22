module

public import MassGap.Bending.Radius

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real Filter Topology
namespace YMMassGap.Bending.Radius

structure Curve (f : ℝ → ℝ) : Prop where
  cont : ContinuousOn f (Ici 0)
  inc : StrictMonoOn f (Ici 0)
  start : f 0 = 0
  stop : Tendsto f atTop (𝓝 1)

variable {f : ℝ → ℝ} {a b : ℝ}

theorem Curve.unit (h : Curve f) (ha : 0 ≤ a) : ‖f a‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (h.start.symm.trans_le (h.inc.monotoneOn le_rfl ha ha))]
  apply ge_of_tendsto h.stop
  filter_upwards [eventually_ge_atTop a] with b hb using h.inc.monotoneOn ha (ha.trans hb) hb

theorem Curve.unique (h : Curve f) (ha : 0 < a) (hu : a < 1) :
    ∃! u, 0 < u ∧ f u = a := by
  obtain ⟨R,hR,hr⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (h.stop.eventually (lt_mem_nhds hu))).exists
  obtain ⟨u,hU,he⟩ := intermediate_value_Icc hR.le
    (h.cont.mono Icc_subset_Ici_self) (show a ∈ Icc _ _ from
      ⟨by rw [h.start];exact ha.le,hr.le⟩)
  have up : 0 < u := hU.1.lt_of_ne (by intro h';rw [← h',h.start] at he;linarith)
  exact ⟨u,⟨up,he⟩,fun v hv => h.inc.injOn (show 0 ≤ v from hv.1.le) up.le (hv.2.trans he.symm)⟩

theorem curve_phi : Curve phi := by
  have hc : Continuous phi := by unfold phi;fun_prop
  refine ⟨hc.continuousOn,strictMonoOn_of_deriv_pos (convex_Ici 0) hc.continuousOn ?_,
    by simp [phi],?_⟩
  · intro x hx
    rw [interior_Ici,mem_Ioi] at hx
    have hg := (hasDerivAt_id' x).div_const 2
    have hd := (((hg.const_add 1).mul hg.neg.exp).const_sub 1).deriv
    unfold phi
    simp only [Pi.mul_apply, Pi.neg_apply] at hd
    rw [hd]
    nlinarith [exp_pos (-(x/2)), mul_pos hx (exp_pos (-(x/2)))]
  · have hh := Real.tendsto_exp_neg_atTop_nhds_zero.add
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
    have h := (hh.const_sub 1).comp (tendsto_id.atTop_mul_const (show 0 < (2:ℝ)⁻¹ by norm_num))
    unfold phi
    simpa [Function.comp_def,← div_eq_mul_inv,add_mul] using h

theorem curve (S : Spectrum) (hx : S.Excited) {t : ℝ} (ht : S.cut < t) :
    Curve (profile S t) := ⟨continuous S ht,strict S hx ht,zero S ht,top S hx ht⟩

abbrev Factor := Ioi (0:ℝ)
variable (ν : Measure Factor) [IsProbabilityMeasure ν]

def mix (f : ℝ → ℝ) (a : ℝ) := ∫ x : Factor, f (a*x.val) ∂ν

omit [IsProbabilityMeasure ν] in
theorem Curve.meas (h : Curve f) (ha : 0 ≤ a) :
    AEStronglyMeasurable (fun x : Factor => f (a*x.val)) ν :=
  (h.cont.comp_continuous (show Continuous (fun x : Factor => a*x.val) by fun_prop)
    (fun x => mul_nonneg ha (le_of_lt x.property))).aestronglyMeasurable

theorem Curve.int (h : Curve f) (ha : 0 ≤ a) :
    Integrable (fun x : Factor => f (a*x.val)) ν :=
  (integrable_const (1:ℝ)).mono' (h.meas ν ha) (Eventually.of_forall fun x =>
    h.unit (mul_nonneg ha (le_of_lt x.property)))

theorem mix_curve (h : Curve f) : Curve (mix ν f) := by
  refine ⟨?_,?_,by simp [mix,h.start],?_⟩
  · intro a ha
    unfold mix
    have H : ∀ᶠ u in 𝓝[Ici (0:ℝ)] a, 0 ≤ u := self_mem_nhdsWithin
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (H.mono fun _ hx => h.meas ν hx)
      (H.mono fun _ hx => Eventually.of_forall fun x =>
        h.unit (mul_nonneg hx (le_of_lt x.property))) (integrable_const _) ?_
    apply Eventually.of_forall
    intro x
    exact (h.cont _ (mul_nonneg ha (le_of_lt x.property))).tendsto.comp
      ((continuous_id.mul (continuous_const (y:=x.val))).continuousWithinAt.tendsto_nhdsWithin
        (fun _ hx => mul_nonneg hx (le_of_lt x.property)))
  · intro a ha b hb hab
    unfold mix
    rw [← sub_pos,← integral_sub (h.int ν hb) (h.int ν ha)]
    have hh (x : Factor) : 0 < f (b*x.val)-f (a*x.val) :=
      sub_pos.mpr (h.inc (mul_nonneg ha (le_of_lt x.property))
        (mul_nonneg hb (le_of_lt x.property)) (mul_lt_mul_of_pos_right hab x.property))
    rw [integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun x => (hh x).le)
      ((h.int ν hb).sub (h.int ν ha))]
    exact (show 0 < ν univ by simp).trans_le (measure_mono fun x _ => (hh x).ne')
  · unfold mix
    have he : (∫ _ : Factor, (1:ℝ) ∂ν) = 1 := by simp
    rw [← he]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      ((eventually_ge_atTop (0:ℝ)).mono fun _ hx => h.meas ν hx)
      ((eventually_ge_atTop (0:ℝ)).mono fun _ hx => Eventually.of_forall fun x =>
        h.unit (mul_nonneg hx (le_of_lt x.property))) (integrable_const _) ?_
    exact Eventually.of_forall fun x => h.stop.comp (tendsto_id.atTop_mul_const x.property)

variable (S : Spectrum)

theorem mixture_limit (hx : S.Excited) (hb : 0 ≤ b) :
    Tendsto (fun t => mix ν (profile S t) (b*t)) atTop (𝓝 (mix ν phi (b*S.edge))) := by
  unfold mix
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_ (integrable_const _) ?_
  · filter_upwards [eventually_gt_atTop S.cut] with t ht using
      (curve S hx ht).meas ν (mul_nonneg hb (S.cut_nonneg.trans ht.le))
  · filter_upwards [eventually_gt_atTop S.cut] with t ht using
      Eventually.of_forall fun x => (curve S hx ht).unit
        (mul_nonneg (mul_nonneg hb (S.cut_nonneg.trans ht.le)) (le_of_lt x.property))
  · apply Eventually.of_forall
    intro x
    simp_rw [mul_right_comm b _ x.val]
    exact scale S (mul_nonneg hb (le_of_lt x.property))

theorem calibrated (hx : S.Excited) (hp : 0 < a) (hu : a < 1) :
    (∃! d, 0 < d ∧ mix ν phi d = a) ∧
    ∀ t, S.cut < t → ∃! u, 0 < u ∧ mix ν (profile S t) u = a :=
  ⟨(mix_curve ν curve_phi).unique hp hu,
    fun _ ht => (mix_curve ν (curve S hx ht)).unique hp hu⟩

theorem inverse (hx : S.Excited) {U : ℝ → ℝ} (hb : 0 < b) (h : mix ν phi b = a)
    (hU : ∀ᶠ t in atTop, 0 < U t ∧ mix ν (profile S t) (U t) = a) :
    Tendsto (fun t => t/U t) atTop (𝓝 (S.edge/b)) := by
  refine Square.inverse (P:=fun t => mix ν (profile S t)) S.nonneg hb
    (mix_curve ν curve_phi).inc h (fun _ hv => mixture_limit ν S hx hv.le) ?_ hU
  filter_upwards [eventually_gt_atTop S.cut] with t ht using
    (mix_curve ν (curve S hx ht)).inc.monotoneOn

end YMMassGap.Bending.Radius
