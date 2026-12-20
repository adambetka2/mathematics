module

public import ym_mass_gap.quantum_rigidity.reciprocal_rigidity
public import ym_mass_gap.quantum_rigidity.minimal_continuum_bridge

/-! Spectral feedback of the first Lanczos residual along Euclidean cooling.
The detector estimate is a hypothesis. No Yang–Mills dynamics is assumed here. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open Set Real Filter Topology MeasureTheory
open YMMassGap.Bending YMMassGap.Response YMMassGap.Crossing YMMassGap.Vacuum
open YMMassGap.QuantumRigidity.ReciprocalRigidity

namespace YMMassGap.QuantumRigidity.DeformationFeedback

variable {S : Spectrum} {t T c : ℝ}

/-- Expectation in the cooled spectral law. -/
def avg (S : Spectrum) (t : ℝ) (f : ℝ → ℝ) :=
  (∫ E, f E * exp (-t * E) ∂S.μ) / S.D t

/-- Positive Lanczos sign, opposite to the cooling tangent. -/
def residual (S : Spectrum) (t E : ℝ) := (E - S.M t) / √(spectralVar S t)

/-- In the spectral representation the normalized amplitude is exp(-tE/2)/√D.
Its pointwise derivative has the opposite sign to the first Lanczos residual. -/
theorem cooling_tangent (ht : S.cut < t) (hv : 0 < spectralVar S t) (E : ℝ) :
    HasDerivAt (fun s => exp (-s * E / 2) / √(S.D s))
      (-(√(spectralVar S t) / 2) * residual S t E * (exp (-t * E / 2) / √(S.D t))) t := by
  have hD := S.pos ht
  have hr := Real.sqrt_pos.mpr hD
  have hv' := Real.sqrt_pos.mpr hv
  have hd := ((((hasDerivAt_id' t).neg.mul_const E).div_const 2).exp).div
    ((S.deriv ht).sqrt hD.ne') hr.ne'
  convert hd using 1
  unfold residual Spectrum.M
  simp only [Pi.neg_apply]
  field_simp
  ring_nf
  simp only [Real.sq_sqrt hD.le]
  ring

/-- Rayleigh quotient of the centered deformation, used only at positive variance. -/
def deformationEnergy (S : Spectrum) (t : ℝ) :=
  avg S t (fun E => E * (E - S.M t)^2) / spectralVar S t

private lemma centered (S : Spectrum) (ht : S.cut < t) (m : ℝ) :
    (∫ E, (E - m)^2 * exp (-t * E) ∂S.μ) =
      second S t - 2*m*S.N t + m^2*S.D t := by
  have he : (fun E => (E - m)^2 * exp (-t * E)) =
      fun E => E*(E*exp (-t*E)) - 2*m*(E*exp (-t*E)) + m^2*exp (-t*E) := by
    funext E; ring
  have h₂ := (second_deriv S ht).1
  have h₁ := (S.moment ht).const_mul (2*m)
  rw [he, integral_add (show Integrable (fun E => E*(E*exp (-t*E)) - 2*m*(E*exp (-t*E))) S.μ from h₂.sub h₁) ((S.finite t ht).const_mul (m^2)),
    integral_sub h₂ h₁, integral_const_mul, integral_const_mul]
  rfl

theorem variance_eq (ht : S.cut < t) :
    spectralVar S t = avg S t (fun E => (E - S.M t)^2) := by
  unfold avg spectralVar
  rw [centered S ht, ← S.mul_mean ht]
  field_simp [(S.pos ht).ne']
  ring

/-- The basis 1,z is orthonormal, H1 = a₀ + b₁z and ⟨z,Hz⟩ = a₁. -/
theorem first_lanczos (ht : S.cut < t) (hv : 0 < spectralVar S t) :
    avg S t (fun _ => 1) = 1 ∧ avg S t (residual S t) = 0 ∧
    avg S t (fun E => residual S t E ^ 2) = 1 ∧
    (∀ E, E = S.M t + √(spectralVar S t) * residual S t E) ∧
    avg S t (fun E => E * residual S t E ^ 2) = deformationEnergy S t := by
  have hr := (Real.sqrt_pos.mpr hv).ne'
  have scale (f : ℝ → ℝ) (a : ℝ) :
      avg S t (fun E => f E / a) = avg S t f / a := by
    unfold avg
    simp_rw [div_mul_eq_mul_div, integral_div]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [avg, one_mul]
    exact div_self (S.pos ht).ne'
  · unfold residual
    rw [scale]
    unfold avg
    simp_rw [sub_mul]
    rw [integral_sub (S.moment ht) ((S.finite t ht).const_mul (S.M t)), integral_const_mul]
    change (S.N t - S.M t * S.D t) / _ / _ = _
    rw [S.mul_mean ht, sub_self, zero_div, zero_div]
  · simp only [residual, div_pow, Real.sq_sqrt hv.le]
    rw [scale, ← variance_eq ht, div_self hv.ne']
  · intro E
    unfold residual
    field_simp
    ring
  · simp only [residual, div_pow, Real.sq_sqrt hv.le, ← mul_div_assoc]
    exact scale _ _

/-- Unnormalized feedback remains meaningful even at zero variance. -/
theorem variance_deriv (h : S.Excited) (ht : S.cut < t) :
    HasDerivAt (spectralVar S)
      (S.M t * spectralVar S t - avg S t (fun E => E * (E - S.M t)^2)) t := by
  have hw : (weightedLaw S h).Excited := (withDensity_absolutelyContinuous _ _).ae_le h
  have hn : (weightedLaw S h).N = second S :=
    funext fun s => weighted_integral h (fun E => E * exp (-s * E))
  have hd : (weightedLaw S h).D t = S.N t := weighted_integral h (fun E => exp (-t * E))
  have h₂ := N_hasDerivAt hw (t := t) ht
  rw [hn] at h₂
  have hi := centered (weightedLaw S h) (t := t) ht (S.M t)
  rw [weighted_integral h, hn, hd] at hi
  have hD := (S.pos ht).ne'
  have d := (h₂.div (S.deriv ht) hD).sub ((M_hasDerivAt h ht).pow 2)
  convert d using 1
  · rfl
  unfold avg
  simp_rw [mul_assoc]
  rw [hi]
  unfold spectralVar Spectrum.M
  norm_num
  field_simp
  ring

theorem feedback (h : S.Excited) (ht : S.cut < t) (hv : 0 < spectralVar S t) :
    HasDerivAt S.M (-spectralVar S t) t ∧
    HasDerivAt (spectralVar S) (spectralVar S t * (S.M t - deformationEnergy S t)) t := by
  refine ⟨M_hasDerivAt h ht, ?_⟩
  convert variance_deriv h ht using 1
  unfold deformationEnergy
  field_simp

/-- A zero variance at a finite cooling time forces a single energy almost everywhere. -/
theorem flat_of_zero (h : S.Excited) (ht : S.cut < t) (hz : spectralVar S t = 0) :
    ∀ s > S.cut, S.M s = S.M t ∧ spectralVar S s = 0 := by
  let m := S.M t
  have hi : Integrable (fun E => (E - m)^2 * exp (-t*E)) S.μ := by
    have he : (fun E => (E - m)^2 * exp (-t * E)) =
        fun E => E*(E*exp (-t*E)) - 2*m*(E*exp (-t*E)) + m^2*exp (-t*E) := by
      funext E; ring
    rw [he]
    exact ((second_deriv S ht).1.sub ((S.moment ht).const_mul (2*m))).add
      ((S.finite t ht).const_mul (m^2))
  rw [variance_eq ht, avg, div_eq_zero_iff] at hz
  have ha := (integral_eq_zero_iff_of_nonneg
    (fun E => mul_nonneg (sq_nonneg _) (exp_pos _).le) hi).mp (hz.resolve_right (S.pos ht).ne')
  have hm : ∀ s > S.cut, S.M s = m := by
    intro s hs
    apply mul_right_cancel₀ (S.pos hs).ne'
    rw [S.mul_mean hs, Spectrum.N, Spectrum.D, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ha] with E he
    change (E - m)^2 * exp (-t * E) = 0 at he
    have hem := sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp he).resolve_right (exp_pos _).ne'))
    rw [hem]
  intro s hs
  have hd : HasDerivAt S.M 0 s :=
    (hasDerivAt_const s m).congr_of_eventuallyEq (eventually_gt_nhds hs |>.mono hm)
  exact ⟨hm s hs, neg_eq_zero.mp ((M_hasDerivAt h hs).unique hd)⟩

/-- Only the positive-variance part of the tail requires a detector. -/
def Detects (S : Spectrum) (T c : ℝ) : Prop :=
  ∀ t ≥ T, 0 < spectralVar S t → c * √(spectralVar S t) ≤ deformationEnergy S t - S.M t

theorem barrier_monotone (h : S.Excited) (hT : S.cut < T) (hc : 0 < c)
    (det : Detects S T c) :
    MonotoneOn (fun t => S.M t - 2 * √(spectralVar S t) / c) (Ici T) := by
  let B := fun t => S.M t - 2 * √(spectralVar S t) / c
  have step : ∀ t ≥ T, ∃ d, HasDerivAt B d t ∧ 0 ≤ d := by
    intro t ht
    have hcut := hT.trans_le ht
    rcases (spectralVar_nonneg h hcut).eq_or_lt with hz | hv
    · refine ⟨0, (hasDerivAt_const t (S.M t)).congr_of_eventuallyEq ?_, le_rfl⟩
      filter_upwards [eventually_gt_nhds hcut] with s hs
      obtain ⟨hm, hv⟩ := flat_of_zero h hcut hz.symm s hs
      simp [B, hm, hv]
    obtain ⟨dm, dv⟩ := feedback h hcut hv
    refine ⟨_, dm.sub (((dv.sqrt hv.ne').const_mul 2).div_const c), ?_⟩
    have hr := Real.sqrt_pos.mpr hv
    have bound := mul_le_mul_of_nonneg_left (det t ht hv) hv.le
    field_simp
    linarith
  apply monotoneOn_of_deriv_nonneg (convex_Ici T)
  · intro t ht
    obtain ⟨_, hd, _⟩ := step t ht
    exact hd.continuousAt.continuousWithinAt
  · intro t ht
    obtain ⟨_, hd, _⟩ := step t (interior_subset ht)
    exact hd.differentiableAt.differentiableWithinAt
  · intro t ht
    obtain ⟨_, hd, hn⟩ := step t (interior_subset ht)
    exact hd.deriv.symm ▸ hn

theorem edge_bound (h : S.Excited) (hT : S.cut < T) (hc : 0 < c)
    (det : Detects S T c) : S.M T - 2 * √(spectralVar S T) / c ≤ S.edge := by
  refine ge_of_tendsto S.mean_limit ?_
  filter_upwards [eventually_ge_atTop T] with t ht
  exact (barrier_monotone h hT hc det (show T ∈ Ici T from le_rfl) ht ht).trans
    (sub_le_self _ (by positivity))

theorem positive_edge (h : S.Excited) (hT : S.cut < T) (hc : 0 < c)
    (det : Detects S T c) (strict : 1 < c * infAngularRigidity S T) : 0 < S.edge := by
  apply lt_of_lt_of_le _ (edge_bound h hT hc det)
  unfold infAngularRigidity at strict
  have hv : 0 < √(spectralVar S T) := by
    by_contra! hn
    rw [le_antisymm hn (Real.sqrt_nonneg _)] at strict
    norm_num at strict
  rw [← mul_div_assoc, lt_div_iff₀ (by positivity)] at strict
  rw [sub_pos, div_lt_iff₀ hc]
  linarith

/-- Power laws saturate the bound for every positive exponent. The mean tends
to zero even though the detector inequality holds with a positive constant. -/
theorem power_law (h : S.Excited) {p : ℝ} (hp : 0 < p)
    (law : ∀ s > S.cut, S.D s = s ^ (-p)) :
    S.edge = 0 ∧ ∀ t > S.cut,
      S.M t = p/t ∧ spectralVar S t = p/t^2 ∧ deformationEnergy S t = (p+2)/t ∧
      deformationEnergy S t - S.M t = (2/√p) * √(spectralVar S t) ∧
      (2/√p) * infAngularRigidity S t = 1 ∧
      S.M t - 2 * √(spectralVar S t) / (2/√p) = 0 := by
  have hm : ∀ s > S.cut, S.M s = p/s := by
    intro s hs
    have hs' := S.cut_nonneg.trans_lt hs
    have hd : HasDerivAt S.D (1 * -p * s ^ (-p - 1)) s :=
      ((hasDerivAt_id' s).rpow_const (p := -p) (Or.inl hs'.ne')).congr_of_eventuallyEq
        ((eventually_gt_nhds hs).mono law)
    have he := (S.deriv hs).unique hd
    rw [Real.rpow_sub_one hs'.ne'] at he
    have hn := neg_eq_iff_eq_neg.mp he
    rw [Spectrum.M, hn, law s hs]
    have hr := Real.rpow_pos_of_pos hs' (-p)
    field_simp
  have hv : ∀ s > S.cut, spectralVar S s = p/s^2 := by
    intro s hs
    have hs' := S.cut_nonneg.trans_lt hs
    have hd := (hasDerivAt_const s p).div (hasDerivAt_id' s) hs'.ne'
    have he := (M_hasDerivAt h hs).unique
      (hd.congr_of_eventuallyEq ((eventually_gt_nhds hs).mono hm))
    simpa [neg_div] using he
  constructor
  · have hl : Tendsto (fun s : ℝ => p/s) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    exact tendsto_nhds_unique S.mean_limit
      (hl.congr' ((eventually_gt_atTop S.cut).mono fun s hs => (hm s hs).symm))
  intro s hs
  have hs' := S.cut_nonneg.trans_lt hs
  have hpv : 0 < spectralVar S s := by rw [hv s hs]; positivity
  have hd := (hasDerivAt_const s p).div ((hasDerivAt_id' s).pow 2) (pow_ne_zero 2 hs'.ne')
  have he := (feedback h hs hpv).2.unique
    (hd.congr_of_eventuallyEq ((eventually_gt_nhds hs).mono hv))
  rw [hm s hs, hv s hs] at he
  norm_num at he
  field_simp at he
  have ha : deformationEnergy S s = (p+2)/s := by
    apply mul_left_cancel₀ hp.ne'
    field_simp
    linarith
  refine ⟨hm s hs, hv s hs, ha, ?_⟩
  rw [ha, hm s hs, infAngularRigidity, hm s hs, hv s hs, Real.sqrt_div hp.le,
    Real.sqrt_sq hs'.le]
  have hr := Real.sqrt_pos.mpr hp
  have hsq := Real.sq_sqrt hp.le
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> linarith

open YMMassGap.QuantumRigidity.MinimalBridge

/-- Lebesgue measure on positive energies realizes the borderline at c = 2. -/
theorem gapless_saturation (hT : 0 < T) :
    gaplessPowerSpectrum.Excited ∧ gaplessPowerSpectrum.edge = 0 ∧
    Detects gaplessPowerSpectrum T 2 ∧
    2 * infAngularRigidity gaplessPowerSpectrum T = 1 := by
  have h : gaplessPowerSpectrum.Excited := by
    change ∀ᵐ E ∂volume.restrict (Ioi (0 : ℝ)), 0 < E
    exact ae_restrict_mem measurableSet_Ioi
  obtain ⟨he, hall⟩ := power_law h (p := 1) zero_lt_one (by
    intro s hs
    rw [gaplessPowerSpectrum_D hs, Real.rpow_neg (le_of_lt (show 0 < s from hs)),
      Real.rpow_one, one_div])
  simp only [Real.sqrt_one, div_one] at hall
  refine ⟨h, he, ?_, (hall T hT).2.2.2.2.1⟩
  intro t ht _
  exact (hall t (hT.trans_le ht)).2.2.2.1.ge

end YMMassGap.QuantumRigidity.DeformationFeedback
