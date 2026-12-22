module

public import Gromov.Physics.Einstein.FlatCorrection.Spherical
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators Topology Real RealInnerProductSpace FourierTransform Convolution SchwartzMap
open Filter Topology Set MeasureTheory

namespace Gromov.Physics.Einstein.FlatCorrection

def e3 (a : Fin 3) : EuclVec := toE3 (eVec a)

@[simp] lemma e3_apply (a k : Fin 3) : e3 a k = if k = a then 1 else 0 := by
  simp [e3, eVec, Pi.single_apply]

lemma norm_e3 (a : Fin 3) : ‖e3 a‖ = 1 := by
  rw [e3, norm_toE3, euclNorm]
  have hsq : euclNormSq (eVec a) = 1 := by
    unfold euclNormSq eVec
    rw [Fin.sum_univ_three]
    fin_cases a <;> simp
  rw [hsq, Real.sqrt_one]

lemma inner_e3_right (z : EuclVec) (a : Fin 3) : ⟪z, e3 a⟫ = z a := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, e3_apply]
  fin_cases a <;> simp

lemma inner_e3_left (a : Fin 3) (z : EuclVec) : ⟪e3 a, z⟫ = z a := by
  rw [real_inner_comm, inner_e3_right]

lemma euclVec_eq_sum_e3 (v : EuclVec) : v = ∑ a : Fin 3, v a • e3 a := by
  ext k
  simp [Finset.sum_apply, Pi.smul_apply, e3_apply]

lemma norm_apply_le_norm_euclVec (v : EuclVec) (a : Fin 3) : |v a| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v a

lemma sum_sq_euclVec (v : EuclVec) : ∑ a : Fin 3, (v a) ^ 2 = ‖v‖ ^ 2 := by
  simpa [euclNormSq] using (norm_toE3_sq (ofE3 v)).symm

lemma norm_le_sum_abs_euclVec (v : EuclVec) : ‖v‖ ≤ ∑ a : Fin 3, |v a| := by
  have hsq : ‖v‖ ^ 2 ≤ (∑ a : Fin 3, |v a|) ^ 2 := by
    rw [← sum_sq_euclVec, Fin.sum_univ_three, Fin.sum_univ_three]
    have h0 := abs_nonneg (v 0)
    have h1 := abs_nonneg (v 1)
    have h2 := abs_nonneg (v 2)
    nlinarith [sq_abs (v 0), sq_abs (v 1), sq_abs (v 2)]
  have hsum_nn : 0 ≤ ∑ a : Fin 3, |v a| :=
    Finset.sum_nonneg (s := Finset.univ) fun (a : Fin 3) _ => abs_nonneg (v a)
  nlinarith [norm_nonneg v, hsum_nn]

lemma contDiff_euclCoord_real (k : Fin 3) : ContDiff ℝ ∞ (fun y : EuclVec => y k) :=
  (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) k).comp ofE3.contDiff

lemma contDiff_euclCoord (k : Fin 3) : ContDiff ℝ ∞ (fun y : EuclVec => (y k : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_euclCoord_real k)

def pderivE (a : Fin 3) (ψ : EuclVec → ℂ) (w : EuclVec) : ℂ :=
  fderiv ℝ ψ w (e3 a)

lemma pderivE_contDiff {ψ : EuclVec → ℂ} (hψ : ContDiff ℝ ∞ ψ) (a : Fin 3) :
    ContDiff ℝ ∞ (pderivE a ψ) :=
  (hψ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma hasDerivAt_pderivE_line {ψ : EuclVec → ℂ} {w : EuclVec}
    (hψ : DifferentiableAt ℝ ψ w) (a : Fin 3) :
    HasDerivAt (fun t : ℝ => ψ (w + t • e3 a)) (pderivE a ψ w) 0 := by
  have hpath : HasDerivAt (fun t : ℝ => w + t • e3 a) (e3 a) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e3 a)).const_add w
  have hfd : HasFDerivAt ψ (fderiv ℝ ψ w) (w + (0 : ℝ) • e3 a) := by
    simpa using hψ.hasFDerivAt
  simpa [Function.comp_def, pderivE] using hfd.comp_hasDerivAt 0 hpath

lemma fderiv_eq_sum_pderivE {ψ : EuclVec → ℂ} (w v : EuclVec) :
    fderiv ℝ ψ w v = ∑ a : Fin 3, (v a : ℂ) * pderivE a ψ w := by
  conv_lhs => rw [euclVec_eq_sum_e3 v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, Complex.real_smul, pderivE]

lemma pderivE_add {f g : EuclVec → ℂ} {w : EuclVec}
    (hf : DifferentiableAt ℝ f w) (hg : DifferentiableAt ℝ g w) (a : Fin 3) :
    pderivE a (fun y => f y + g y) w = pderivE a f w + pderivE a g w := by
  exact (hasDerivAt_pderivE_line (hf.add hg) a).unique
    ((hasDerivAt_pderivE_line hf a).fun_add (hasDerivAt_pderivE_line hg a))

lemma pderivE_sub {f g : EuclVec → ℂ} {w : EuclVec}
    (hf : DifferentiableAt ℝ f w) (hg : DifferentiableAt ℝ g w) (a : Fin 3) :
    pderivE a (fun y => f y - g y) w = pderivE a f w - pderivE a g w := by
  exact (hasDerivAt_pderivE_line (hf.sub hg) a).unique
    ((hasDerivAt_pderivE_line hf a).fun_sub (hasDerivAt_pderivE_line hg a))

lemma pderivE_mul {f g : EuclVec → ℂ} {w : EuclVec}
    (hf : DifferentiableAt ℝ f w) (hg : DifferentiableAt ℝ g w) (a : Fin 3) :
    pderivE a (fun y => f y * g y) w = pderivE a f w * g w + f w * pderivE a g w := by
  have h2 := (hasDerivAt_pderivE_line hf a).fun_mul (hasDerivAt_pderivE_line hg a)
  simp only [zero_smul, add_zero] at h2
  exact (hasDerivAt_pderivE_line (hf.mul hg) a).unique h2

lemma pderivE_const_mul {f : EuclVec → ℂ} {w : EuclVec} (c : ℂ)
    (hf : DifferentiableAt ℝ f w) (a : Fin 3) :
    pderivE a (fun y => c * f y) w = c * pderivE a f w := by
  exact (hasDerivAt_pderivE_line (hf.const_mul c) a).unique
    ((hasDerivAt_pderivE_line hf a).const_mul c)

lemma pderivE_sum {ι : Type*} (s : Finset ι) {f : ι → EuclVec → ℂ} {w : EuclVec}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) w) (a : Fin 3) :
    pderivE a (fun y => ∑ i ∈ s, f i y) w = ∑ i ∈ s, pderivE a (f i) w := by
  have hdiff : DifferentiableAt ℝ (fun y => ∑ i ∈ s, f i y) w :=
    DifferentiableAt.fun_sum hf
  have h1 := hasDerivAt_pderivE_line hdiff a
  have h2 : HasDerivAt (fun t : ℝ => ∑ i ∈ s, f i (w + t • e3 a)) (∑ i ∈ s, pderivE a (f i) w) 0 :=
    HasDerivAt.fun_sum fun i hi => hasDerivAt_pderivE_line (hf i hi) a
  exact h1.unique h2

lemma pderivE_ofReal_coord (k a : Fin 3) (w : EuclVec) :
    pderivE a (fun y : EuclVec => (y k : ℂ)) w = if k = a then 1 else 0 := by
  have hcd : ContDiff ℝ ∞ (fun y : EuclVec => (y k : ℂ)) := contDiff_euclCoord k
  have h1 := hasDerivAt_pderivE_line (hcd.differentiable (by simp) w) a
  have harg : (fun t : ℝ => (((w + t • e3 a) k : ℝ) : ℂ)) =
      fun t : ℝ => (w k : ℂ) + (t : ℂ) * (if k = a then (1 : ℂ) else 0) := by
    funext t
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e3_apply]
    split_ifs <;> push_cast <;> ring
  rw [harg] at h1
  have h2 : HasDerivAt (fun t : ℝ => (w k : ℂ) + (t : ℂ) * (if k = a then (1 : ℂ) else 0))
      (if k = a then 1 else 0) 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt.mul_const (if k = a then (1 : ℂ) else 0)).const_add (w k : ℂ)
  exact h1.unique h2

def chiBump : ContDiffBump (0 : ℝ) := ⟨2, 3, by norm_num, by norm_num⟩

def chi (r : ℝ) : ℝ := (1 / 2 : ℝ) * (chiBump r + chiBump (-r))

lemma chi_contDiff : ContDiff ℝ ∞ chi :=
  contDiff_const.mul (chiBump.contDiff.add (chiBump.contDiff.comp contDiff_neg))

lemma deriv_chi_contDiff : ContDiff ℝ ∞ (deriv chi) := by
  have heq : deriv chi = fun r : ℝ => fderiv ℝ chi r 1 :=
    funext fun r => ((chi_contDiff.differentiable (by simp) r).hasFDerivAt.hasDerivAt).deriv
  rw [heq]
  exact (chi_contDiff.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma chi_even (r : ℝ) : chi (-r) = chi r := by
  unfold chi; simp only [neg_neg]; ring

lemma chi_nonneg (r : ℝ) : 0 ≤ chi r := by
  unfold chi; linarith [chiBump.nonneg (x := r), chiBump.nonneg (x := -r)]

lemma chi_le_one (r : ℝ) : chi r ≤ 1 := by
  unfold chi; linarith [chiBump.le_one (x := r), chiBump.le_one (x := -r)]

lemma chi_eq_one {r : ℝ} (hr : |r| ≤ 2) : chi r = 1 := by
  have h1 : chiBump r = 1 :=
    chiBump.one_of_mem_closedBall (by simpa [chiBump, Metric.mem_closedBall, Real.dist_eq] using hr)
  have h2 : chiBump (-r) = 1 :=
    chiBump.one_of_mem_closedBall (by simpa [chiBump, Metric.mem_closedBall, Real.dist_eq, abs_neg] using hr)
  unfold chi; rw [h1, h2]; ring

lemma chi_eq_zero {r : ℝ} (hr : 3 ≤ |r|) : chi r = 0 := by
  have h1 : chiBump r = 0 := by
    by_contra hne
    have hm : r ∈ Metric.ball (0 : ℝ) 3 := by
      rw [show (3 : ℝ) = chiBump.rOut from rfl, ← chiBump.support_eq]; exact hne
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hm
    linarith
  have h2 : chiBump (-r) = 0 := by
    by_contra hne
    have hm : -r ∈ Metric.ball (0 : ℝ) 3 := by
      rw [show (3 : ℝ) = chiBump.rOut from rfl, ← chiBump.support_eq]; exact hne
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_neg] at hm
    linarith
  unfold chi; rw [h1, h2]; ring

lemma chi_hasCompactSupport : HasCompactSupport chi :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-3 : ℝ)) (b := 3)) fun r hr => by
    by_contra hnot
    apply hr
    apply chi_eq_zero
    by_contra hlt
    push Not at hlt
    exact hnot (abs_le.mp hlt.le)

lemma deriv_chi_eq_zero_of_lt_two {r : ℝ} (hr : |r| < 2) : deriv chi r = 0 := by
  have hev : chi =ᶠ[𝓝 r] fun _ => (1 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hr] with s hs
    exact chi_eq_one hs.le
  rw [hev.deriv_eq, deriv_const]

lemma deriv_chi_eq_zero_of_gt_three {r : ℝ} (hr : 3 < |r|) : deriv chi r = 0 := by
  have hev : chi =ᶠ[𝓝 r] fun _ => (0 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hr] with s hs
    exact chi_eq_zero hs.le
  rw [hev.deriv_eq, deriv_const]

lemma deriv_deriv_chi_eq_zero_of_lt_two {r : ℝ} (hr : |r| < 2) : deriv (deriv chi) r = 0 := by
  have hev : deriv chi =ᶠ[𝓝 r] fun _ => (0 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hr] with s hs
    exact deriv_chi_eq_zero_of_lt_two hs
  rw [hev.deriv_eq, deriv_const]

lemma deriv_deriv_chi_eq_zero_of_gt_three {r : ℝ} (hr : 3 < |r|) : deriv (deriv chi) r = 0 := by
  have hev : deriv chi =ᶠ[𝓝 r] fun _ => (0 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hr] with s hs
    exact deriv_chi_eq_zero_of_gt_three hs
  rw [hev.deriv_eq, deriv_const]

def M_chi1 : ℝ :=
  1 + (Classical.choose ((isCompact_Icc (a := (-3 : ℝ)) (b := 3)).exists_bound_of_continuousOn
    (chi_contDiff.continuous_deriv (by simp)).continuousOn))

def M_chi2 : ℝ :=
  1 + (Classical.choose ((isCompact_Icc (a := (-3 : ℝ)) (b := 3)).exists_bound_of_continuousOn
    (deriv_chi_contDiff.continuous_deriv (by simp)).continuousOn))

lemma deriv_chi_abs_le (r : ℝ) : |deriv chi r| ≤ M_chi1 := by
  have hspec := Classical.choose_spec
    ((isCompact_Icc (a := (-3 : ℝ)) (b := 3)).exists_bound_of_continuousOn
      (chi_contDiff.continuous_deriv (by simp)).continuousOn)
  set B := Classical.choose ((isCompact_Icc (a := (-3 : ℝ)) (b := 3)).exists_bound_of_continuousOn
    (chi_contDiff.continuous_deriv (by simp)).continuousOn)
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hspec 0 (by norm_num))
  by_cases h : |r| ≤ 3
  · have hmem : r ∈ Set.Icc (-3 : ℝ) 3 := abs_le.mp h
    have hb := hspec r hmem
    rw [Real.norm_eq_abs] at hb
    unfold M_chi1; linarith
  · push Not at h
    rw [deriv_chi_eq_zero_of_gt_three h, abs_zero]
    unfold M_chi1; linarith

lemma M_chi1_pos : 0 < M_chi1 := by
  have hspec := Classical.choose_spec
    ((isCompact_Icc (a := (-3 : ℝ)) (b := 3)).exists_bound_of_continuousOn
      (chi_contDiff.continuous_deriv (by simp)).continuousOn)
  have hB0 : 0 ≤ Classical.choose ((isCompact_Icc (a := (-3 : ℝ)) (b := 3)).exists_bound_of_continuousOn
      (chi_contDiff.continuous_deriv (by simp)).continuousOn) :=
    le_trans (norm_nonneg _) (hspec 0 (by norm_num))
  unfold M_chi1; linarith

lemma deriv_deriv_chi_abs_le (r : ℝ) : |deriv (deriv chi) r| ≤ M_chi2 := by
  have hspec := Classical.choose_spec
    ((isCompact_Icc (a := (-3 : ℝ)) (b := 3)).exists_bound_of_continuousOn
      (deriv_chi_contDiff.continuous_deriv (by simp)).continuousOn)
  set B := Classical.choose ((isCompact_Icc (a := (-3 : ℝ)) (b := 3)).exists_bound_of_continuousOn
    (deriv_chi_contDiff.continuous_deriv (by simp)).continuousOn)
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hspec 0 (by norm_num))
  by_cases h : |r| ≤ 3
  · have hmem : r ∈ Set.Icc (-3 : ℝ) 3 := abs_le.mp h
    have hb := hspec r hmem
    rw [Real.norm_eq_abs] at hb
    unfold M_chi2; linarith
  · push Not at h
    rw [deriv_deriv_chi_eq_zero_of_gt_three h, abs_zero]
    unfold M_chi2; linarith

lemma M_chi2_pos : 0 < M_chi2 := by
  have hspec := Classical.choose_spec
    ((isCompact_Icc (a := (-3 : ℝ)) (b := 3)).exists_bound_of_continuousOn
      (deriv_chi_contDiff.continuous_deriv (by simp)).continuousOn)
  have hB0 : 0 ≤ Classical.choose ((isCompact_Icc (a := (-3 : ℝ)) (b := 3)).exists_bound_of_continuousOn
      (deriv_chi_contDiff.continuous_deriv (by simp)).continuousOn) :=
    le_trans (norm_nonneg _) (hspec 0 (by norm_num))
  unfold M_chi2; linarith

private def splitCoord (a : Fin 3) : EuclVec ≃ᵐ ℝ × (Fin 2 → ℝ) :=
  ofE3.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) a)

private lemma splitCoord_measurePreserving (a : Fin 3) :
    MeasurePreserving (splitCoord a) volume (volume.prod volume) :=
  ofE3_measurePreserving.trans (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) a)

private lemma splitCoord_symm_coord (a : Fin 3) (t : ℝ) (y : Fin 2 → ℝ) :
    (splitCoord a).symm (t, y) a = t := by
  change (Fin.insertNth (α := fun _ => ℝ) a t y) a = t
  simp

private lemma splitCoord_symm_add (a : Fin 3) (t s : ℝ) (y : Fin 2 → ℝ) :
    (splitCoord a).symm (t + s, y) = (splitCoord a).symm (t, y) + s • e3 a := by
  ext k
  by_cases hka : k = a
  · subst hka
    simp [splitCoord_symm_coord, PiLp.add_apply, PiLp.smul_apply, e3_apply]
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e3_apply, hka, ↓reduceIte, mul_zero, add_zero]
    change (Fin.insertNth (α := fun _ => ℝ) a (t + s) y) k = (Fin.insertNth (α := fun _ => ℝ) a t y) k
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hka
    simp

private lemma splitCoord_symm_ne_zero (a : Fin 3) (t : ℝ) {y : Fin 2 → ℝ} (hy : y ≠ 0) :
    (splitCoord a).symm (t, y) ≠ 0 := by
  intro h0
  apply hy
  funext j
  have h := congrArg (fun v : EuclVec => v (a.succAbove j)) h0
  change (Fin.insertNth (α := fun _ => ℝ) a t y) (a.succAbove j) = 0 at h
  simpa using h

private lemma splitCoord_symm_inner (a : Fin 3) (t : ℝ) (y : Fin 2 → ℝ) (ζ : EuclVec) :
    ⟪(splitCoord a).symm (t, y), ζ⟫ = t * ζ a + ⟪(splitCoord a).symm (0, y), ζ⟫ := by
  have h : (splitCoord a).symm (t, y) = (splitCoord a).symm (0, y) + t • e3 a := by
    simpa using splitCoord_symm_add a 0 t y
  rw [h, inner_add_left, inner_smul_left, conj_trivial, inner_e3_left]
  ring

theorem fourier_pderiv_of_punctured {F G : EuclVec → ℂ} {a : Fin 3}
    (hF_supp : ∀ z : EuclVec, 3 < ‖z‖ → F z = 0)
    (hF_int : Integrable F volume) (hG_int : Integrable G volume)
    (hderiv : ∀ z : EuclVec, z ≠ 0 → HasDerivAt (fun t : ℝ => F (z + t • e3 a)) (G z) 0)
    (ζ : EuclVec) :
    ((2 * π * ζ a : ℝ) * Complex.I) * 𝓕 F ζ = 𝓕 G ζ := by
  have hG_supp : ∀ z : EuclVec, 3 < ‖z‖ → G z = 0 := fun z hz => by
    have hz_ne : z ≠ 0 := fun h0 => by rw [h0, norm_zero] at hz; linarith
    have hev : (fun t : ℝ => F (z + t • e3 a)) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℂ) := by
      have hopen : IsOpen { t : ℝ | 3 < ‖z + t • e3 a‖ } :=
        isOpen_lt continuous_const (continuous_const.add (continuous_id.smul continuous_const)).norm
      filter_upwards [hopen.mem_nhds (by simpa using hz)] with t ht
      exact hF_supp _ ht
    exact (hderiv z hz_ne).unique ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq hev)
  rw [Real.fourier_eq', Real.fourier_eq']
  simp_rw [smul_eq_mul]
  let e := splitCoord a
  have hmp := splitCoord_measurePreserving a
  let eF : EuclVec → ℂ := fun z => Complex.exp ((↑(-2 * π * ⟪z, ζ⟫)) * Complex.I) * F z
  let eG : EuclVec → ℂ := fun z => Complex.exp ((↑(-2 * π * ⟪z, ζ⟫)) * Complex.I) * G z
  have heF_int : Integrable eF volume := by
    have := (Real.fourierIntegral_convergent_iff (V := EuclVec) (E := ℂ) (μ := volume) ζ).mpr hF_int
    exact this.congr (Eventually.of_forall fun z => by
      simp [eF, Circle.smul_def, Real.fourierChar_apply, mul_neg, neg_mul])
  have heG_int : Integrable eG volume := by
    have := (Real.fourierIntegral_convergent_iff (V := EuclVec) (E := ℂ) (μ := volume) ζ).mpr hG_int
    exact this.congr (Eventually.of_forall fun z => by
      simp [eG, Circle.smul_def, Real.fourierChar_apply, mul_neg, neg_mul])
  have heF_prod : Integrable (fun p : ℝ × (Fin 2 → ℝ) => eF (e.symm p)) (volume.prod volume) :=
    hmp.symm.integrable_comp_of_integrable heF_int
  have heG_prod : Integrable (fun p : ℝ × (Fin 2 → ℝ) => eG (e.symm p)) (volume.prod volume) :=
    hmp.symm.integrable_comp_of_integrable heG_int
  change ((2 * π * ζ a : ℝ) * Complex.I) * (∫ z, eF z) = ∫ z, eG z
  rw [← hmp.symm.integral_comp' (g := eF), ← hmp.symm.integral_comp' (g := eG),
      integral_prod_symm _ heF_prod, integral_prod_symm _ heG_prod, ← integral_const_mul]
  refine integral_congr_ae ?_
  have hne0 : ∀ᵐ y : Fin 2 → ℝ ∂volume, y ≠ 0 := by
    rw [ae_iff]; simp
  filter_upwards [hne0, heF_prod.prod_left_ae, heG_prod.prod_left_ae] with y hy hFy hGy

  have hgt3 : ∀ t : ℝ, 3 < |t| → 3 < ‖e.symm (t, y)‖ := fun t ht => by
    have h1 := norm_apply_le_norm_euclVec (e.symm (t, y)) a
    rw [splitCoord_symm_coord] at h1
    linarith
  have heF_eq_Icc : ∫ t : ℝ, eF (e.symm (t, y)) = ∫ t in (-4 : ℝ)..4, eF (e.symm (t, y)) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-4 : ℝ) ≤ 4),
        ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ Set.Icc (-4 : ℝ) 4
    · simp [Set.indicator_of_mem ht]
    · simp only [Set.indicator_of_notMem ht]
      have h3 : 3 < |t| := by
        by_contra hle; push Not at hle
        exact ht ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
      simp [eF, hF_supp _ (hgt3 t h3)]
  have heG_eq_Icc : ∫ t : ℝ, eG (e.symm (t, y)) = ∫ t in (-4 : ℝ)..4, eG (e.symm (t, y)) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-4 : ℝ) ≤ 4),
        ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ Set.Icc (-4 : ℝ) 4
    · simp [Set.indicator_of_mem ht]
    · simp only [Set.indicator_of_notMem ht]
      have h3 : 3 < |t| := by
        by_contra hle; push Not at hle
        exact ht ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
      simp [eG, hG_supp _ (hgt3 t h3)]
  rw [heF_eq_Icc, heG_eq_Icc]
  have hd_line : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ => eF (e.symm (s, y)))
        ((-(((2 * π * ζ a : ℝ) * Complex.I))) * eF (e.symm (t, y)) + eG (e.symm (t, y))) t := fun t => by
    have hdF : HasDerivAt (fun s : ℝ => F (e.symm (s, y))) (G (e.symm (t, y))) t := by
      have h0 := hderiv (e.symm (t, y)) (splitCoord_symm_ne_zero a t hy)
      have hshift : HasDerivAt (fun s : ℝ => s - t) 1 t := by simpa using (hasDerivAt_id t).sub_const t
      have hc := h0.scomp_of_eq t hshift (sub_self t).symm
      have hfun : ((fun s : ℝ => F (e.symm (t, y) + s • e3 a)) ∘ fun s => s - t) =
          fun s => F (e.symm (s, y)) := by
        funext s
        simp only [Function.comp_apply]
        have hadd : e.symm (t, y) + (s - t) • e3 a = e.symm (s, y) := by
          rw [← splitCoord_symm_add a t (s - t) y, add_sub_cancel]
        rw [hadd]
      simpa [hfun] using hc
    have hdExp : HasDerivAt (fun s : ℝ => Complex.exp ((↑(-2 * π * ⟪e.symm (s, y), ζ⟫)) * Complex.I))
        ((-(((2 * π * ζ a : ℝ) * Complex.I))) *
          Complex.exp ((↑(-2 * π * ⟪e.symm (t, y), ζ⟫)) * Complex.I)) t := by
      have harg : (fun s : ℝ => ((↑(-2 * π * ⟪e.symm (s, y), ζ⟫) : ℂ) * Complex.I)) =
          fun s : ℝ => ((s : ℂ) * (-(((2 * π * ζ a : ℝ) * Complex.I))) +
            ((↑(-2 * π * ⟪e.symm (0, y), ζ⟫) : ℂ) * Complex.I)) := by
        funext s
        rw [splitCoord_symm_inner]
        push_cast; ring
      have hlin : HasDerivAt (fun s : ℝ => (↑(-2 * π * ⟪e.symm (s, y), ζ⟫) : ℂ) * Complex.I)
          (-(((2 * π * ζ a : ℝ) * Complex.I))) t := by
        rw [harg]
        have h := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const
          (-(((2 * π * ζ a : ℝ) * Complex.I)))).add_const
          ((↑(-2 * π * ⟪e.symm (0, y), ζ⟫) : ℂ) * Complex.I)
        simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] at h
        exact h
      simpa [mul_comm] using hlin.cexp
    simpa [eF, eG, mul_assoc] using hdExp.fun_mul hdF
  have hint_deriv : IntervalIntegrable
      (fun t : ℝ => (-(((2 * π * ζ a : ℝ) * Complex.I))) * eF (e.symm (t, y)) + eG (e.symm (t, y)))
      volume (-4) 4 :=
    (hFy.const_mul _).intervalIntegrable.add hGy.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd_line t) hint_deriv
  have h4 : eF (e.symm (4, y)) = 0 := by simp [eF, hF_supp _ (hgt3 4 (by norm_num))]
  have hm4 : eF (e.symm (-4, y)) = 0 := by simp [eF, hF_supp _ (hgt3 (-4) (by norm_num))]
  rw [h4, hm4, sub_zero,
      intervalIntegral.integral_add (hFy.const_mul _).intervalIntegrable hGy.intervalIntegrable,
      intervalIntegral.integral_const_mul] at hftc
  have heq : ((2 * π * ζ a : ℝ) * Complex.I) * (∫ t in (-4 : ℝ)..4, eF (e.symm (t, y))) =
      ∫ t in (-4 : ℝ)..4, eG (e.symm (t, y)) := by
    have := eq_neg_of_add_eq_zero_right hftc
    simpa [neg_mul] using this.symm
  exact heq

def radKernel (p : ℕ) (ψ : EuclVec → ℂ) (z : EuclVec) : ℂ :=
  if z = 0 then 0
  else ((chi ‖z‖ * (‖z‖ : ℝ) ^ ((p : ℤ) - 2) : ℝ) : ℂ) * ψ (‖z‖⁻¹ • z)

def annRem (p : ℕ) (a : Fin 3) (ψ : EuclVec → ℂ) (z : EuclVec) : ℂ :=
  if z = 0 then 0
  else ((deriv chi ‖z‖ * (‖z‖ : ℝ) ^ ((p : ℤ) - 2) * (z a / ‖z‖) : ℝ) : ℂ) * ψ (‖z‖⁻¹ • z)

def angDeriv (p : ℕ) (a : Fin 3) (ψ : EuclVec → ℂ) (w : EuclVec) : ℂ :=
  ((((p : ℝ) - 2) * w a : ℝ) : ℂ) * ψ w + pderivE a ψ w -
    ∑ b : Fin 3, ((w a * w b : ℝ) : ℂ) * pderivE b ψ w

lemma angDeriv_contDiff {ψ : EuclVec → ℂ} (hψ : ContDiff ℝ ∞ ψ) (p : ℕ) (a : Fin 3) :
    ContDiff ℝ ∞ (angDeriv p a ψ) := by
  have hwa : ContDiff ℝ ∞ (fun w : EuclVec => (w a : ℂ)) := contDiff_euclCoord a
  have h1 : ContDiff ℝ ∞ (fun w : EuclVec => ((((p : ℝ) - 2) * w a : ℝ) : ℂ) * ψ w) := by
    have heq : (fun w : EuclVec => ((((p : ℝ) - 2) * w a : ℝ) : ℂ) * ψ w) =
        fun w => ((((p : ℝ) - 2 : ℝ) : ℂ) * (w a : ℂ)) * ψ w := by
      funext w; push_cast; ring
    rw [heq]
    exact (contDiff_const.mul hwa).mul hψ
  have h2 : ContDiff ℝ ∞ (pderivE a ψ) := pderivE_contDiff hψ a
  have h3 : ContDiff ℝ ∞ (fun w : EuclVec => ∑ b : Fin 3, ((w a * w b : ℝ) : ℂ) * pderivE b ψ w) :=
    ContDiff.sum fun b _ => by
      have heq : (fun w : EuclVec => ((w a * w b : ℝ) : ℂ) * pderivE b ψ w) =
          fun w => ((w a : ℂ) * (w b : ℂ)) * pderivE b ψ w := by
        funext w; push_cast; ring
      rw [heq]
      exact (hwa.mul (contDiff_euclCoord b)).mul (pderivE_contDiff hψ b)
  exact (h1.add h2).sub h3

lemma norm_angDeriv_le {ψ : EuclVec → ℂ} {M0 M1 : ℝ} (_hM0 : 0 ≤ M0) (_hM1 : 0 ≤ M1)
    (h0 : ∀ w : EuclVec, ‖w‖ = 1 → ‖ψ w‖ ≤ M0)
    (h1 : ∀ b : Fin 3, ∀ w : EuclVec, ‖w‖ = 1 → ‖pderivE b ψ w‖ ≤ M1)
    {p : ℕ} (hp : p ≤ 3) (a : Fin 3) {w : EuclVec} (hw : ‖w‖ = 1) :
    ‖angDeriv p a ψ w‖ ≤ 2 * M0 + 4 * M1 := by
  have hwa : |w a| ≤ 1 := by simpa [hw] using norm_apply_le_norm_euclVec w a
  have hp_abs : |(p : ℝ) - 2| ≤ 2 := by
    rw [abs_le]
    have hp' : (p : ℝ) ≤ 3 := Nat.cast_le.mpr hp
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    constructor <;> linarith
  have ht1 : ‖((((p : ℝ) - 2) * w a : ℝ) : ℂ) * ψ w‖ ≤ 2 * M0 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    calc
      |(p : ℝ) - 2| * |w a| * ‖ψ w‖ ≤ (2 * 1) * M0 :=
        mul_le_mul (mul_le_mul hp_abs hwa (abs_nonneg _) (by norm_num)) (h0 w hw) (norm_nonneg _) (by norm_num)
      _ = 2 * M0 := by ring
  have ht2 : ‖pderivE a ψ w‖ ≤ M1 := h1 a w hw
  have ht3 : ‖∑ b : Fin 3, ((w a * w b : ℝ) : ℂ) * pderivE b ψ w‖ ≤ 3 * M1 := by
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ b : Fin 3, ‖((w a * w b : ℝ) : ℂ) * pderivE b ψ w‖
          ≤ ∑ _b : Fin 3, M1 := Finset.sum_le_sum fun b _ => by
            have hwb : |w b| ≤ 1 := by simpa [hw] using norm_apply_le_norm_euclVec w b
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
            calc
              |w a| * |w b| * ‖pderivE b ψ w‖ ≤ (1 * 1) * M1 :=
                mul_le_mul (mul_le_mul hwa hwb (abs_nonneg _) zero_le_one) (h1 b w hw) (norm_nonneg _) (by norm_num)
              _ = M1 := by ring
      _ = 3 * M1 := by simp
  unfold angDeriv
  calc
    ‖((((p : ℝ) - 2) * w a : ℝ) : ℂ) * ψ w + pderivE a ψ w -
        ∑ b : Fin 3, ((w a * w b : ℝ) : ℂ) * pderivE b ψ w‖
        ≤ ‖((((p : ℝ) - 2) * w a : ℝ) : ℂ) * ψ w + pderivE a ψ w‖ +
          ‖∑ b : Fin 3, ((w a * w b : ℝ) : ℂ) * pderivE b ψ w‖ := norm_sub_le _ _
    _ ≤ (‖((((p : ℝ) - 2) * w a : ℝ) : ℂ) * ψ w‖ + ‖pderivE a ψ w‖) +
          ‖∑ b : Fin 3, ((w a * w b : ℝ) : ℂ) * pderivE b ψ w‖ := by gcongr; exact norm_add_le _ _
    _ ≤ (2 * M0 + M1) + 3 * M1 := by linarith
    _ = 2 * M0 + 4 * M1 := by ring

lemma norm_pderivE_angDeriv_le {ψ : EuclVec → ℂ} {M0 M1 M2 : ℝ} (_hM0 : 0 ≤ M0) (_hM1 : 0 ≤ M1) (_hM2 : 0 ≤ M2)
    (hψ : ContDiff ℝ ∞ ψ)
    (h0 : ∀ w : EuclVec, ‖w‖ = 1 → ‖ψ w‖ ≤ M0)
    (h1 : ∀ b : Fin 3, ∀ w : EuclVec, ‖w‖ = 1 → ‖pderivE b ψ w‖ ≤ M1)
    (h2 : ∀ c b : Fin 3, ∀ w : EuclVec, ‖w‖ = 1 → ‖pderivE c (pderivE b ψ) w‖ ≤ M2)
    {p : ℕ} (hp : p ≤ 3) (a c : Fin 3) {w : EuclVec} (hw : ‖w‖ = 1) :
    ‖pderivE c (angDeriv p a ψ) w‖ ≤ 2 * M0 + 8 * M1 + 4 * M2 := by
  have hwa : |w a| ≤ 1 := by simpa [hw] using norm_apply_le_norm_euclVec w a
  have hp_abs : |(p : ℝ) - 2| ≤ 2 := by
    rw [abs_le]
    have hp' : (p : ℝ) ≤ 3 := Nat.cast_le.mpr hp
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    constructor <;> linarith
  have hcoord : ∀ k : Fin 3, ContDiff ℝ ∞ (fun y : EuclVec => (y k : ℂ)) := contDiff_euclCoord
  have h1_cd : ContDiff ℝ ∞ (fun y : EuclVec => ((((p : ℝ) - 2 : ℝ) : ℂ) * (y a : ℂ)) * ψ y) :=
    (contDiff_const.mul (hcoord a)).mul hψ
  have h2_cd : ContDiff ℝ ∞ (pderivE a ψ) := pderivE_contDiff hψ a
  have h3_cd : ∀ b : Fin 3, ContDiff ℝ ∞ (fun y : EuclVec => ((y a : ℂ) * (y b : ℂ)) * pderivE b ψ y) :=
    fun b => ((hcoord a).mul (hcoord b)).mul (pderivE_contDiff hψ b)
  have heq : angDeriv p a ψ = fun y =>
      (((((p : ℝ) - 2 : ℝ) : ℂ) * (y a : ℂ)) * ψ y + pderivE a ψ y) -
        ∑ b : Fin 3, ((y a : ℂ) * (y b : ℂ)) * pderivE b ψ y := by
    funext y; unfold angDeriv; push_cast; ring
  rw [heq,
      pderivE_sub ((h1_cd.add h2_cd).differentiable (by simp) w)
        ((ContDiff.sum fun b _ => h3_cd b).differentiable (by simp) w) c,
      pderivE_add (h1_cd.differentiable (by simp) w) (h2_cd.differentiable (by simp) w) c,
      pderivE_sum Finset.univ (fun b _ => (h3_cd b).differentiable (by simp) w) c]
  have hd1 : pderivE c (fun y : EuclVec => ((((p : ℝ) - 2 : ℝ) : ℂ) * (y a : ℂ)) * ψ y) w =
      ((((p : ℝ) - 2 : ℝ) : ℂ) * (if a = c then 1 else 0)) * ψ w +
        ((((p : ℝ) - 2 : ℝ) : ℂ) * (w a : ℂ)) * pderivE c ψ w := by
    rw [pderivE_mul ((contDiff_const.mul (hcoord a)).differentiable (by simp) w) (hψ.differentiable (by simp) w) c,
        pderivE_const_mul _ ((hcoord a).differentiable (by simp) w) c, pderivE_ofReal_coord]
  have hd3 : ∀ b : Fin 3,
      pderivE c (fun y : EuclVec => ((y a : ℂ) * (y b : ℂ)) * pderivE b ψ y) w =
        ((if a = c then 1 else 0) * (w b : ℂ) + (w a : ℂ) * (if b = c then 1 else 0)) * pderivE b ψ w +
          ((w a : ℂ) * (w b : ℂ)) * pderivE c (pderivE b ψ) w := fun b => by
    rw [pderivE_mul (((hcoord a).mul (hcoord b)).differentiable (by simp) w)
          ((pderivE_contDiff hψ b).differentiable (by simp) w) c,
        pderivE_mul ((hcoord a).differentiable (by simp) w) ((hcoord b).differentiable (by simp) w) c,
        pderivE_ofReal_coord, pderivE_ofReal_coord]
  have hn1 : ‖pderivE c (fun y : EuclVec => ((((p : ℝ) - 2 : ℝ) : ℂ) * (y a : ℂ)) * ψ y) w‖ ≤
      2 * M0 + 2 * M1 := by
    rw [hd1]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hite : ‖(if a = c then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
      calc
        |(p : ℝ) - 2| * ‖if a = c then (1 : ℂ) else 0‖ * ‖ψ w‖ ≤ (2 * 1) * M0 :=
          mul_le_mul (mul_le_mul hp_abs hite (norm_nonneg _) (by norm_num)) (h0 w hw) (norm_nonneg _) (by norm_num)
        _ = 2 * M0 := by ring
    · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      calc
        |(p : ℝ) - 2| * |w a| * ‖pderivE c ψ w‖ ≤ (2 * 1) * M1 :=
          mul_le_mul (mul_le_mul hp_abs hwa (abs_nonneg _) (by norm_num)) (h1 c w hw) (norm_nonneg _) (by norm_num)
        _ = 2 * M1 := by ring
  have hn2 : ‖pderivE c (pderivE a ψ) w‖ ≤ M2 := h2 c a w hw
  have hn3 : ‖∑ b : Fin 3, pderivE c (fun y : EuclVec => ((y a : ℂ) * (y b : ℂ)) * pderivE b ψ y) w‖ ≤
      6 * M1 + 3 * M2 := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ b : Fin 3,
        ‖pderivE c (fun y : EuclVec => ((y a : ℂ) * (y b : ℂ)) * pderivE b ψ y) w‖ ≤ 2 * M1 + M2 := fun b => by
      rw [hd3 b]
      have hwb : |w b| ≤ 1 := by simpa [hw] using norm_apply_le_norm_euclVec w b
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        have hcoef : ‖(if a = c then (1 : ℂ) else 0) * (w b : ℂ) + (w a : ℂ) * (if b = c then (1 : ℂ) else 0)‖ ≤ 2 := by
          refine (norm_add_le _ _).trans ?_
          have hia : ‖(if a = c then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
          have hib : ‖(if b = c then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
          have s1 : ‖(if a = c then (1 : ℂ) else 0) * (w b : ℂ)‖ ≤ 1 := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            simpa using mul_le_mul hia hwb (abs_nonneg _) zero_le_one
          have s2 : ‖(w a : ℂ) * (if b = c then (1 : ℂ) else 0)‖ ≤ 1 := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            simpa using mul_le_mul hwa hib (norm_nonneg _) zero_le_one
          linarith
        exact mul_le_mul hcoef (h1 b w hw) (norm_nonneg _) (by norm_num)
      · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        calc
          |w a| * |w b| * ‖pderivE c (pderivE b ψ) w‖ ≤ (1 * 1) * M2 :=
            mul_le_mul (mul_le_mul hwa hwb (abs_nonneg _) zero_le_one) (h2 c b w hw) (norm_nonneg _) (by norm_num)
          _ = M2 := by ring
    calc
      ∑ b : Fin 3, ‖pderivE c (fun y : EuclVec => ((y a : ℂ) * (y b : ℂ)) * pderivE b ψ y) w‖
          ≤ ∑ _b : Fin 3, (2 * M1 + M2) := Finset.sum_le_sum fun b _ => hterm b
      _ = 6 * M1 + 3 * M2 := by simp; ring
  calc
    ‖(pderivE c (fun y : EuclVec => ((((p : ℝ) - 2 : ℝ) : ℂ) * (y a : ℂ)) * ψ y) w + pderivE c (pderivE a ψ) w) -
        ∑ b : Fin 3, pderivE c (fun y : EuclVec => ((y a : ℂ) * (y b : ℂ)) * pderivE b ψ y) w‖
        ≤ ‖pderivE c (fun y : EuclVec => ((((p : ℝ) - 2 : ℝ) : ℂ) * (y a : ℂ)) * ψ y) w + pderivE c (pderivE a ψ) w‖ +
          ‖∑ b : Fin 3, pderivE c (fun y : EuclVec => ((y a : ℂ) * (y b : ℂ)) * pderivE b ψ y) w‖ := norm_sub_le _ _
    _ ≤ (‖pderivE c (fun y : EuclVec => ((((p : ℝ) - 2 : ℝ) : ℂ) * (y a : ℂ)) * ψ y) w‖ + ‖pderivE c (pderivE a ψ) w‖) +
          ‖∑ b : Fin 3, pderivE c (fun y : EuclVec => ((y a : ℂ) * (y b : ℂ)) * pderivE b ψ y) w‖ := by
            gcongr; exact norm_add_le _ _
    _ ≤ ((2 * M0 + 2 * M1) + M2) + (6 * M1 + 3 * M2) := by linarith
    _ = 2 * M0 + 8 * M1 + 4 * M2 := by ring

lemma radKernel_eq_zero_of_gt_three (p : ℕ) (ψ : EuclVec → ℂ) {z : EuclVec} (hz : 3 < ‖z‖) :
    radKernel p ψ z = 0 := by
  unfold radKernel
  split_ifs with h0
  · rfl
  · have hχ : chi ‖z‖ = 0 := chi_eq_zero (by rw [abs_of_nonneg (norm_nonneg z)]; linarith)
    simp [hχ]

lemma radKernel_hasCompactSupport (p : ℕ) (ψ : EuclVec → ℂ) :
    HasCompactSupport (radKernel p ψ) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : EuclVec) 3) fun z hz => by
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt; push Not at hgt
    exact hz (radKernel_eq_zero_of_gt_three p ψ hgt)

lemma annRem_eq_zero_of_lt_two (p : ℕ) (a : Fin 3) (ψ : EuclVec → ℂ) {z : EuclVec} (hz : ‖z‖ < 2) :
    annRem p a ψ z = 0 := by
  unfold annRem
  split_ifs with h0
  · rfl
  · have hχ : deriv chi ‖z‖ = 0 :=
      deriv_chi_eq_zero_of_lt_two (by rw [abs_of_nonneg (norm_nonneg z)]; exact hz)
    simp [hχ]

lemma annRem_eq_zero_of_gt_three (p : ℕ) (a : Fin 3) (ψ : EuclVec → ℂ) {z : EuclVec} (hz : 3 < ‖z‖) :
    annRem p a ψ z = 0 := by
  unfold annRem
  split_ifs with h0
  · rfl
  · have hχ : deriv chi ‖z‖ = 0 :=
      deriv_chi_eq_zero_of_gt_three (by rw [abs_of_nonneg (norm_nonneg z)]; exact hz)
    simp [hχ]

lemma radKernel_integrable (p : ℕ) {ψ : EuclVec → ℂ} (hψ : Continuous ψ) :
    Integrable (radKernel p ψ) volume := by
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : EuclVec) 1).exists_bound_of_continuousOn hψ.continuousOn
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM (e3 0) (by simp [norm_e3]))
  have hmeas : Measurable (radKernel p ψ) := by
    unfold radKernel
    refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
    refine (Complex.continuous_ofReal.measurable.comp ?_).mul
      (hψ.measurable.comp (continuous_norm.measurable.inv.smul measurable_id))
    exact (chi_contDiff.continuous.measurable.comp continuous_norm.measurable).mul
      (continuous_norm.measurable.pow_const _)
  have hdom_vec : Integrable (fun x : Vec 3 => (closedBallE 3).indicator
      (fun x => (3 : ℝ) ^ p * M * (euclNormSq x)⁻¹) x) volume := by
    rw [integrable_indicator_iff (closedBallE_isCompact 3).isClosed.measurableSet]
    exact (integrableOn_inv_euclNormSq_closedBallE 3).const_mul ((3 : ℝ) ^ p * M)
  have hdom : Integrable (fun z : EuclVec => (closedBallE 3).indicator
      (fun x => (3 : ℝ) ^ p * M * (euclNormSq x)⁻¹) (ofE3 z)) volume :=
    ofE3_measurePreserving.integrable_comp_of_integrable hdom_vec
  refine hdom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  by_cases hz0 : z = 0
  · subst hz0
    rw [radKernel]
    simp only [↓reduceIte, norm_zero]
    exact Set.indicator_nonneg (fun x _ => by have := euclNormSq_nonneg x; positivity) _
  · by_cases hle : ‖z‖ ≤ 3
    · have hmem : ofE3 z ∈ closedBallE 3 := by
        show euclNorm (ofE3 z) ≤ 3; rwa [← norm_toE3, toE3_ofE3]
      rw [Set.indicator_of_mem hmem]
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hunit : ‖‖z‖⁻¹ • z‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz_pos.ne']
      have hψb : ‖ψ (‖z‖⁻¹ • z)‖ ≤ M := hM _ (by simpa [Metric.mem_sphere, dist_zero_right] using hunit)
      have hzpow : ‖z‖ ^ ((p : ℤ) - 2) = ‖z‖ ^ p * (‖z‖ ^ 2)⁻¹ := by
        rw [zpow_sub₀ hz_pos.ne', zpow_natCast, zpow_two, ← sq, div_eq_mul_inv]
      have hnorm_sq : euclNormSq (ofE3 z) = ‖z‖ ^ 2 := by
        rw [← norm_toE3_sq, toE3_ofE3]
      unfold radKernel
      simp only [hz0, ↓reduceIte]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (chi_nonneg _), abs_of_nonneg (zpow_nonneg hz_pos.le _), hzpow, hnorm_sq]
      calc
        chi ‖z‖ * (‖z‖ ^ p * (‖z‖ ^ 2)⁻¹) * ‖ψ (‖z‖⁻¹ • z)‖
            ≤ 1 * ((3 : ℝ) ^ p * (‖z‖ ^ 2)⁻¹) * M := by
              refine mul_le_mul (mul_le_mul (chi_le_one _) ?_ (by positivity) zero_le_one) hψb (norm_nonneg _) (by positivity)
              exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz_pos.le hle p) (inv_nonneg.mpr (sq_nonneg _))
        _ = (3 : ℝ) ^ p * M * (‖z‖ ^ 2)⁻¹ := by ring
    · push Not at hle
      rw [radKernel_eq_zero_of_gt_three p ψ hle, norm_zero]
      exact Set.indicator_nonneg (fun x _ => by have := euclNormSq_nonneg x; positivity) _

lemma integral_norm_radKernel_le (p : ℕ) {ψ : EuclVec → ℂ} (hψ : Continuous ψ)
    {M0 : ℝ} (_hM0 : 0 ≤ M0) (h0 : ∀ w : EuclVec, ‖w‖ = 1 → ‖ψ w‖ ≤ M0) :
    ∫ z : EuclVec, ‖radKernel p ψ z‖ ≤ 12 * π * (3 : ℝ) ^ p * M0 := by
  have hint := (radKernel_integrable p hψ).norm
  have htr : ∫ z : EuclVec, ‖radKernel p ψ z‖ = ∫ x : Vec 3, ‖radKernel p ψ (toE3 x)‖ :=
    (toE3_measurePreserving.integral_comp toE3.toHomeomorph.measurableEmbedding (fun z => ‖radKernel p ψ z‖)).symm
  rw [htr]
  have hint_v : Integrable (fun x : Vec 3 => ‖radKernel p ψ (toE3 x)‖) volume :=
    toE3_measurePreserving.integrable_comp_of_integrable hint
  have hsupp : ∀ x : Vec 3, x ∉ closedBallE 3 → ‖radKernel p ψ (toE3 x)‖ = 0 := fun x hx => by
    have hgt : 3 < ‖toE3 x‖ := by rw [norm_toE3]; exact lt_of_not_ge hx
    rw [radKernel_eq_zero_of_gt_three p ψ hgt, norm_zero]
  rw [integral_eq_spherical_ball (R := 3) (by norm_num) hint_v hsupp]
  have hpt_eq : ∀ r : ℝ, 0 < r → ∀ θ φ : ℝ,
      (r ^ 2 * Real.sin θ) • ‖radKernel p ψ (toE3 (r • sphDir θ φ))‖ =
        Real.sin θ * (chi r * r ^ p * ‖ψ (toE3 (sphDir θ φ))‖) := fun r hr_pos θ φ => by
    have hnorm : ‖toE3 (r • sphDir θ φ)‖ = r := by
      rw [norm_toE3]; simpa [sphMap3] using euclNorm_sphMap3 (p := ![r, θ, φ]) hr_pos.le
    have hne : toE3 (r • sphDir θ φ) ≠ 0 := fun h => by rw [h, norm_zero] at hnorm; linarith
    have hdir : r⁻¹ • toE3 (r • sphDir θ φ) = toE3 (sphDir θ φ) := by
      ext k; simp [toE3_apply, hr_pos.ne']
    have hzpow : r ^ ((p : ℤ) - 2) = r ^ p * (r ^ 2)⁻¹ := by
      rw [zpow_sub₀ hr_pos.ne', zpow_natCast, zpow_two, ← sq, div_eq_mul_inv]
    unfold radKernel
    simp only [hne, ↓reduceIte]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (chi_nonneg _), abs_of_nonneg (zpow_nonneg (norm_nonneg _) _), hnorm, hdir, hzpow,
        smul_eq_mul]
    field_simp [hr_pos.ne']
  have hpt : ∀ r ∈ Set.Ioo (0 : ℝ) 3, ∀ θ ∈ Set.Ioo (0 : ℝ) π, ∀ φ ∈ Set.Ioo (0 : ℝ) (2 * π),
      (r ^ 2 * Real.sin θ) • ‖radKernel p ψ (toE3 (r • sphDir θ φ))‖ ≤
        Real.sin θ * ((3 : ℝ) ^ p * M0) := fun r hr θ hθ φ _ => by
    have hr_pos : 0 < r := hr.1
    have hsin_nn : 0 ≤ Real.sin θ := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le
    rw [hpt_eq r hr_pos θ φ]
    refine mul_le_mul_of_nonneg_left ?_ hsin_nn
    have hunit : ‖toE3 (sphDir θ φ)‖ = 1 := by rw [norm_toE3, euclNorm_sphDir]
    have hψ_le : ‖ψ (toE3 (sphDir θ φ))‖ ≤ M0 := h0 _ hunit
    calc
      chi r * r ^ p * ‖ψ (toE3 (sphDir θ φ))‖
          ≤ (1 * (3 : ℝ) ^ p) * M0 :=
            mul_le_mul (mul_le_mul (chi_le_one r) (pow_le_pow_left₀ hr_pos.le hr.2.le p) (by positivity) zero_le_one)
              hψ_le (norm_nonneg _) (by positivity)
      _ = (3 : ℝ) ^ p * M0 := by ring
  have hbox_int : ∀ r ∈ Set.Ioo (0 : ℝ) 3, ∀ θ ∈ Set.Ioo (0 : ℝ) π,
      IntegrableOn (fun φ => (r ^ 2 * Real.sin θ) • ‖radKernel p ψ (toE3 (r • sphDir θ φ))‖)
        (Set.Ioo (0 : ℝ) (2 * π)) volume := fun r hr θ _ => by
    have hcont_φ : Continuous (fun φ : ℝ => Real.sin θ * (chi r * r ^ p * ‖ψ (toE3 (sphDir θ φ))‖)) :=
      continuous_const.mul (continuous_const.mul (hψ.comp
        (toE3.continuous.comp (sphDir_contDiff.continuous.comp (continuous_const.prodMk continuous_id)))).norm)
    refine ((hcont_φ.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self).congr_fun
      (fun φ _ => (hpt_eq r hr.1 θ φ).symm) measurableSet_Ioo
  have hbound_φ : ∀ r ∈ Set.Ioo (0 : ℝ) 3, ∀ θ ∈ Set.Ioo (0 : ℝ) π,
      (∫ φ in Set.Ioo (0 : ℝ) (2 * π), (r ^ 2 * Real.sin θ) • ‖radKernel p ψ (toE3 (r • sphDir θ φ))‖) ≤
        2 * π * Real.sin θ * ((3 : ℝ) ^ p * M0) := fun r hr θ hθ => by
    calc
      ∫ φ in Set.Ioo (0 : ℝ) (2 * π), (r ^ 2 * Real.sin θ) • ‖radKernel p ψ (toE3 (r • sphDir θ φ))‖
          ≤ ∫ _φ in Set.Ioo (0 : ℝ) (2 * π), Real.sin θ * ((3 : ℝ) ^ p * M0) :=
            setIntegral_mono_on (hbox_int r hr θ hθ) (integrableOn_const (hs := measure_Ioo_lt_top.ne))
              measurableSet_Ioo fun φ hφ => hpt r hr θ hθ φ hφ
      _ = 2 * π * Real.sin θ * ((3 : ℝ) ^ p * M0) := by
            rw [setIntegral_const, Measure.real_def, Real.volume_Ioo, sub_zero,
                ENNReal.toReal_ofReal (by positivity), smul_eq_mul]; ring
  have hbound_θ : ∀ r ∈ Set.Ioo (0 : ℝ) 3,
      (∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in Set.Ioo (0 : ℝ) (2 * π),
        (r ^ 2 * Real.sin θ) • ‖radKernel p ψ (toE3 (r • sphDir θ φ))‖) ≤
        4 * π * ((3 : ℝ) ^ p * M0) := fun r hr => by
    have hcont_θ : Continuous (fun θ : ℝ => ∫ φ in Set.Ioo (0 : ℝ) (2 * π),
        (r ^ 2 * Real.sin θ) • ‖radKernel p ψ (toE3 (r • sphDir θ φ))‖) := by
      have heq : (fun θ : ℝ => ∫ φ in Set.Ioo (0 : ℝ) (2 * π),
            (r ^ 2 * Real.sin θ) • ‖radKernel p ψ (toE3 (r • sphDir θ φ))‖) =
          fun θ => ∫ φ in Set.Icc (0 : ℝ) (2 * π),
            Real.sin θ * (chi r * r ^ p * ‖ψ (toE3 (sphDir θ φ))‖) := by
        funext θ
        rw [← MeasureTheory.integral_Icc_eq_integral_Ioo]
        exact integral_congr_ae (Eventually.of_forall fun φ => hpt_eq r hr.1 θ φ)
      rw [heq]
      refine continuous_parametric_integral_of_continuous
        (f := fun θ φ => Real.sin θ * (chi r * r ^ p * ‖ψ (toE3 (sphDir θ φ))‖)) ?_ isCompact_Icc
      change Continuous (fun q : ℝ × ℝ => Real.sin q.1 * (chi r * r ^ p * ‖ψ (toE3 (sphDir q.1 q.2))‖))
      exact (Real.continuous_sin.comp continuous_fst).mul
        (continuous_const.mul (hψ.comp (toE3.continuous.comp sphDir_contDiff.continuous)).norm)
    have hint_θ : IntegrableOn (fun θ : ℝ => ∫ φ in Set.Ioo (0 : ℝ) (2 * π),
        (r ^ 2 * Real.sin θ) • ‖radKernel p ψ (toE3 (r • sphDir θ φ))‖) (Set.Ioo (0 : ℝ) π) volume :=
      (hcont_θ.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hint_sin : IntegrableOn (fun θ : ℝ => 2 * π * Real.sin θ * ((3 : ℝ) ^ p * M0))
        (Set.Ioo (0 : ℝ) π) volume :=
      (((continuous_const.mul Real.continuous_sin).mul continuous_const).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ioo_subset_Icc_self
    calc
      ∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in Set.Ioo (0 : ℝ) (2 * π),
          (r ^ 2 * Real.sin θ) • ‖radKernel p ψ (toE3 (r • sphDir θ φ))‖
          ≤ ∫ θ in Set.Ioo (0 : ℝ) π, 2 * π * Real.sin θ * ((3 : ℝ) ^ p * M0) :=
            setIntegral_mono_on hint_θ hint_sin measurableSet_Ioo fun θ hθ => hbound_φ r hr θ hθ
      _ = 2 * π * ((3 : ℝ) ^ p * M0) * ∫ θ in Set.Ioo (0 : ℝ) π, Real.sin θ := by
            rw [← integral_const_mul]
            exact integral_congr_ae (Eventually.of_forall fun θ => by ring)
      _ = 4 * π * ((3 : ℝ) ^ p * M0) := by
            have hsin_int : ∫ θ in Set.Ioo (0 : ℝ) π, Real.sin θ = 2 := by
              rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
                  ← intervalIntegral.integral_of_le Real.pi_pos.le,
                  integral_sin, Real.cos_zero, Real.cos_pi]; ring
            rw [hsin_int]; ring
  have hint_r : IntegrableOn (fun r : ℝ => ∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in Set.Ioo (0 : ℝ) (2 * π),
      (r ^ 2 * Real.sin θ) • ‖radKernel p ψ (toE3 (r • sphDir θ φ))‖) (Set.Ioo (0 : ℝ) 3) volume := by
    have hcont_r2 : Continuous (fun r : ℝ =>
        (chi r * r ^ p) * ∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in Set.Ioo (0 : ℝ) (2 * π),
          Real.sin θ * ‖ψ (toE3 (sphDir θ φ))‖) :=
      (chi_contDiff.continuous.mul (continuous_id.pow p)).mul continuous_const
    refine ((hcont_r2.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self).congr_fun
      (fun r hr => ?_) measurableSet_Ioo
    dsimp only
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun φ _ => ?_
    rw [hpt_eq r hr.1 θ φ]; ring
  calc
    ∫ r in Set.Ioo (0 : ℝ) 3, ∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in Set.Ioo (0 : ℝ) (2 * π),
        (r ^ 2 * Real.sin θ) • ‖radKernel p ψ (toE3 (r • sphDir θ φ))‖
        ≤ ∫ _r in Set.Ioo (0 : ℝ) 3, 4 * π * ((3 : ℝ) ^ p * M0) :=
          setIntegral_mono_on hint_r (integrableOn_const (hs := measure_Ioo_lt_top.ne))
            measurableSet_Ioo fun r hr => hbound_θ r hr
    _ = 12 * π * (3 : ℝ) ^ p * M0 := by
          rw [setIntegral_const, Measure.real_def, Real.volume_Ioo, sub_zero,
              ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]; ring

private lemma hasDerivAt_norm_shift {z : EuclVec} (hz : z ≠ 0) (a : Fin 3) :
    HasDerivAt (fun t : ℝ => ‖z + t • e3 a‖) (z a / ‖z‖) 0 := by
  have hsq : ∀ t : ℝ, ‖z + t • e3 a‖ ^ 2 = ‖z‖ ^ 2 + 2 * z a * t + t ^ 2 := fun t => by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, conj_trivial,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_e3,
        inner_e3_right, inner_e3_left]
    ring
  have hd_sq : HasDerivAt (fun t : ℝ => ‖z + t • e3 a‖ ^ 2) (2 * z a) 0 := by
    simp_rw [hsq]
    have h1 : HasDerivAt (fun t : ℝ => ‖z‖ ^ 2 + 2 * z a * t) (2 * z a) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * z a)).const_add (‖z‖ ^ 2)
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).fun_pow 2
    simpa using h1.fun_add h2
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h0sq : ‖z‖ ^ 2 = ‖z + (0 : ℝ) • e3 a‖ ^ 2 := by simp
  have hsqrt := (Real.hasDerivAt_sqrt (sq_pos_of_pos hpos).ne').comp_of_eq 0 hd_sq h0sq
  have hfun : ((fun s => Real.sqrt s) ∘ fun t : ℝ => ‖z + t • e3 a‖ ^ 2) = fun t => ‖z + t • e3 a‖ := by
    funext t; simp [Real.sqrt_sq (norm_nonneg _)]
  rw [hfun, Real.sqrt_sq hpos.le] at hsqrt
  have hval : 1 / (2 * ‖z‖) * (2 * z a) = z a / ‖z‖ := by field_simp [hpos.ne']
  rwa [hval] at hsqrt

private lemma hasDerivAt_unit_shift {z : EuclVec} (hz : z ≠ 0) (a : Fin 3) :
    HasDerivAt (fun t : ℝ => ‖z + t • e3 a‖⁻¹ • (z + t • e3 a))
      (‖z‖⁻¹ • (e3 a - (z a / ‖z‖) • (‖z‖⁻¹ • z))) 0 := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h0n : ‖z + (0 : ℝ) • e3 a‖ = ‖z‖ := by simp
  have hd_n := hasDerivAt_norm_shift hz a
  have hd_inv : HasDerivAt (fun t : ℝ => ‖z + t • e3 a‖⁻¹) (-(z a / ‖z‖) / ‖z‖ ^ 2) 0 := by
    have h := hd_n.fun_inv (by rw [h0n]; exact hpos.ne')
    exact h.congr_deriv (by rw [h0n])
  have hd_v : HasDerivAt (fun t : ℝ => z + t • e3 a) (e3 a) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e3 a)).const_add z
  have hprod := hd_inv.fun_smul hd_v
  refine hprod.congr_deriv ?_
  simp only [zero_smul, add_zero, smul_sub, smul_smul]
  ext k
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hpos.ne']; ring

theorem hasDerivAt_radKernel_pos {p : ℕ} (hp : 1 ≤ p) {ψ : EuclVec → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    (a : Fin 3) {z : EuclVec} (hz : z ≠ 0) :
    HasDerivAt (fun t : ℝ => radKernel p ψ (z + t • e3 a))
      (annRem p a ψ z + radKernel (p - 1) (angDeriv p a ψ) z) 0 := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h0n : ‖z‖ = ‖z + (0 : ℝ) • e3 a‖ := by simp
  have hne_near : ∀ᶠ t in 𝓝 (0 : ℝ), z + t • e3 a ≠ 0 := by
    have hopen : IsOpen { t : ℝ | z + t • e3 a ≠ 0 } :=
      isOpen_ne.preimage (continuous_const.add (continuous_id.smul continuous_const))
    exact hopen.mem_nhds (by simpa using hz)
  have hev : (fun t : ℝ => radKernel p ψ (z + t • e3 a)) =ᶠ[𝓝 (0 : ℝ)]
      fun t => ((chi ‖z + t • e3 a‖ * ‖z + t • e3 a‖ ^ ((p : ℤ) - 2) : ℝ) : ℂ) *
        ψ (‖z + t • e3 a‖⁻¹ • (z + t • e3 a)) :=
    hne_near.mono fun t ht => by simp [radKernel, ht]
  have hd_n := hasDerivAt_norm_shift hz a
  have hd_chi : HasDerivAt (fun t : ℝ => chi ‖z + t • e3 a‖) (deriv chi ‖z‖ * (z a / ‖z‖)) 0 := by
    have h1 := (chi_contDiff.differentiable (by simp) ‖z‖).hasDerivAt
    simpa [Function.comp_def] using h1.comp_of_eq 0 hd_n h0n
  have hd_pow : HasDerivAt (fun t : ℝ => ‖z + t • e3 a‖ ^ ((p : ℤ) - 2))
      (((p : ℝ) - 2) * ‖z‖ ^ ((p : ℤ) - 3) * (z a / ‖z‖)) 0 := by
    have h1 := hasDerivAt_zpow ((p : ℤ) - 2) ‖z‖ (Or.inl hpos.ne')
    have hc := h1.comp_of_eq 0 hd_n h0n
    have hexp : ((p : ℤ) - 2) - 1 = (p : ℤ) - 3 := by omega
    have hcast : (((p : ℤ) - 2 : ℤ) : ℝ) = (p : ℝ) - 2 := by push_cast; ring
    simpa [Function.comp_def, hexp, hcast] using hc
  have hd_rad_real : HasDerivAt (fun t : ℝ => chi ‖z + t • e3 a‖ * ‖z + t • e3 a‖ ^ ((p : ℤ) - 2))
      (deriv chi ‖z‖ * (z a / ‖z‖) * ‖z‖ ^ ((p : ℤ) - 2) +
        chi ‖z‖ * (((p : ℝ) - 2) * ‖z‖ ^ ((p : ℤ) - 3) * (z a / ‖z‖))) 0 := by
    simpa using hd_chi.fun_mul hd_pow
  have hd_rad : HasDerivAt (fun t : ℝ => ((chi ‖z + t • e3 a‖ * ‖z + t • e3 a‖ ^ ((p : ℤ) - 2) : ℝ) : ℂ))
      ((deriv chi ‖z‖ * (z a / ‖z‖) * ‖z‖ ^ ((p : ℤ) - 2) +
        chi ‖z‖ * (((p : ℝ) - 2) * ‖z‖ ^ ((p : ℤ) - 3) * (z a / ‖z‖)) : ℝ) : ℂ) 0 :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hd_rad_real
  have hd_unit := hasDerivAt_unit_shift hz a
  set u : EuclVec := ‖z‖⁻¹ • z
  have h0u : ‖z + (0 : ℝ) • e3 a‖⁻¹ • (z + (0 : ℝ) • e3 a) = u := by simp [u]
  have hd_ψ : HasDerivAt (fun t : ℝ => ψ (‖z + t • e3 a‖⁻¹ • (z + t • e3 a)))
      (fderiv ℝ ψ u (‖z‖⁻¹ • (e3 a - (z a / ‖z‖) • u))) 0 := by
    have hfd : HasFDerivAt ψ (fderiv ℝ ψ u) (‖z + (0 : ℝ) • e3 a‖⁻¹ • (z + (0 : ℝ) • e3 a)) := by
      rw [h0u]; exact (hψ.differentiable (by simp) u).hasFDerivAt
    exact hfd.comp_hasDerivAt 0 hd_unit
  have hprod := (hd_rad.fun_mul hd_ψ).congr_of_eventuallyEq hev
  have hu_a : u a = z a / ‖z‖ := by
    simp [u, PiLp.smul_apply, div_eq_inv_mul]
  have hfd_eq : fderiv ℝ ψ u (‖z‖⁻¹ • (e3 a - (z a / ‖z‖) • u)) =
      ((‖z‖⁻¹ : ℝ) : ℂ) * (pderivE a ψ u - ∑ b : Fin 3, ((u a * u b : ℝ) : ℂ) * pderivE b ψ u) := by
    rw [map_smul, Complex.real_smul, map_sub, map_smul, Complex.real_smul,
        fderiv_eq_sum_pderivE u u, Finset.mul_sum]
    congr 1
    unfold pderivE
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← hu_a]; push_cast; ring
  have hp_sub : ((p - 1 : ℕ) : ℤ) - 2 = (p : ℤ) - 3 := by omega
  have hpow_mul : ‖z‖ ^ ((p : ℤ) - 2) * ‖z‖⁻¹ = ‖z‖ ^ ((p : ℤ) - 3) := by
    rw [← zpow_neg_one, ← zpow_add₀ hpos.ne']; congr 1; omega
  have hval :
      ((deriv chi ‖z‖ * (z a / ‖z‖) * ‖z‖ ^ ((p : ℤ) - 2) +
          chi ‖z‖ * (((p : ℝ) - 2) * ‖z‖ ^ ((p : ℤ) - 3) * (z a / ‖z‖)) : ℝ) : ℂ) *
        ψ (‖z + (0 : ℝ) • e3 a‖⁻¹ • (z + (0 : ℝ) • e3 a)) +
      ((chi ‖z + (0 : ℝ) • e3 a‖ * ‖z + (0 : ℝ) • e3 a‖ ^ ((p : ℤ) - 2) : ℝ) : ℂ) *
        fderiv ℝ ψ u (‖z‖⁻¹ • (e3 a - (z a / ‖z‖) • u)) =
      annRem p a ψ z + radKernel (p - 1) (angDeriv p a ψ) z := by
    simp only [zero_smul, add_zero]
    rw [hfd_eq]
    unfold annRem radKernel angDeriv
    simp only [hz, ↓reduceIte]
    rw [hp_sub]
    change _ * ψ u + ((chi ‖z‖ * ‖z‖ ^ ((p : ℤ) - 2) : ℝ) : ℂ) *
        (((‖z‖⁻¹ : ℝ) : ℂ) * (pderivE a ψ u - ∑ b : Fin 3, ((u a * u b : ℝ) : ℂ) * pderivE b ψ u)) =
      ((deriv chi ‖z‖ * ‖z‖ ^ ((p : ℤ) - 2) * (z a / ‖z‖) : ℝ) : ℂ) * ψ u +
      ((chi ‖z‖ * ‖z‖ ^ ((p : ℤ) - 3) : ℝ) : ℂ) *
        (((((p : ℝ) - 2) * u a : ℝ) : ℂ) * ψ u + pderivE a ψ u -
          ∑ b : Fin 3, ((u a * u b : ℝ) : ℂ) * pderivE b ψ u)
    rw [hu_a]
    have hcombine : ((chi ‖z‖ * ‖z‖ ^ ((p : ℤ) - 2) : ℝ) : ℂ) * ((‖z‖⁻¹ : ℝ) : ℂ) =
        ((chi ‖z‖ * ‖z‖ ^ ((p : ℤ) - 3) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, mul_assoc, hpow_mul]
    rw [← mul_assoc ((chi ‖z‖ * ‖z‖ ^ ((p : ℤ) - 2) : ℝ) : ℂ), hcombine]
    push_cast; ring
  rwa [hval] at hprod

private lemma volume_closedBall_three_le :
    (volume (Metric.closedBall (0 : EuclVec) 3)).toReal ≤ 216 := by
  have hsub : Metric.closedBall (0 : EuclVec) 3 ⊆
      ofE3 ⁻¹' (Set.pi Set.univ fun _ : Fin 3 => Set.Icc (-3 : ℝ) 3) := fun z hz k _ => by
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have hk := (norm_apply_le_norm_euclVec z k).trans hz
    exact abs_le.mp hk
  have hbox : volume (ofE3 ⁻¹' (Set.pi Set.univ fun _ : Fin 3 => Set.Icc (-3 : ℝ) 3)) =
      ENNReal.ofReal 216 := by
    rw [ofE3_measurePreserving.measure_preimage
      (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet]
    change Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))
        (Set.pi Set.univ fun _ : Fin 3 => Set.Icc (-3 : ℝ) 3) = ENNReal.ofReal 216
    rw [Measure.pi_pi]
    simp only [Real.volume_Icc, Fin.prod_univ_three]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hle : volume (Metric.closedBall (0 : EuclVec) 3) ≤ ENNReal.ofReal 216 := by
    rw [← hbox]; exact measure_mono hsub
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_ofReal (by norm_num)] at this

lemma annRem_integrable (p : ℕ) (a : Fin 3) {ψ : EuclVec → ℂ} (hψ : Continuous ψ) :
    Integrable (annRem p a ψ) volume := by
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : EuclVec) 1).exists_bound_of_continuousOn hψ.continuousOn
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM (e3 0) (by simp [norm_e3]))
  have hmeas : Measurable (annRem p a ψ) := by
    unfold annRem
    refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
    refine (Complex.continuous_ofReal.measurable.comp ?_).mul
      (hψ.measurable.comp (continuous_norm.measurable.inv.smul measurable_id))
    exact (((chi_contDiff.continuous_deriv (by simp)).measurable.comp continuous_norm.measurable).mul
      (continuous_norm.measurable.pow_const _)).mul
      ((contDiff_euclCoord_real a).continuous.measurable.div continuous_norm.measurable)
  have hdom : Integrable ((Metric.closedBall (0 : EuclVec) 3).indicator
      (fun _ => M_chi1 * (3 : ℝ) ^ p * M)) volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (hs := measure_closedBall_lt_top.ne))
  refine hdom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  by_cases hlt : ‖z‖ < 2
  · rw [annRem_eq_zero_of_lt_two p a ψ hlt, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => by have := M_chi1_pos; positivity) _
  · push Not at hlt
    by_cases hgt : 3 < ‖z‖
    · rw [annRem_eq_zero_of_gt_three p a ψ hgt, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => by have := M_chi1_pos; positivity) _
    · push Not at hgt
      have hmem : z ∈ Metric.closedBall (0 : EuclVec) 3 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hgt
      rw [Set.indicator_of_mem hmem]
      have hz_pos : 0 < ‖z‖ := by linarith
      have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
      have hunit : ‖‖z‖⁻¹ • z‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz_pos.ne']
      have hψb : ‖ψ (‖z‖⁻¹ • z)‖ ≤ M := hM _ (by simpa [Metric.mem_sphere, dist_zero_right] using hunit)
      have hpow : ‖z‖ ^ ((p : ℤ) - 2) ≤ (3 : ℝ) ^ p := by
        rw [zpow_sub₀ hz_pos.ne', zpow_natCast, zpow_two, ← sq, div_le_iff₀ (sq_pos_of_pos hz_pos)]
        have h1 : ‖z‖ ^ p ≤ (3 : ℝ) ^ p := pow_le_pow_left₀ hz_pos.le hgt p
        have h2 : (1 : ℝ) ≤ ‖z‖ ^ 2 := by nlinarith
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) p]
      have hrat : |z a / ‖z‖| ≤ 1 := by
        rw [abs_div, abs_of_pos hz_pos, div_le_one hz_pos]
        exact norm_apply_le_norm_euclVec z a
      unfold annRem
      simp only [hz_ne, ↓reduceIte]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (zpow_nonneg hz_pos.le _)]
      have hchi := deriv_chi_abs_le ‖z‖
      have := M_chi1_pos
      calc
        |deriv chi ‖z‖| * ‖z‖ ^ ((p : ℤ) - 2) * |z a / ‖z‖| * ‖ψ (‖z‖⁻¹ • z)‖
            ≤ (M_chi1 * (3 : ℝ) ^ p * 1) * M :=
              mul_le_mul (mul_le_mul (mul_le_mul hchi hpow (zpow_nonneg hz_pos.le _) (by positivity))
                hrat (abs_nonneg _) (by positivity)) hψb (norm_nonneg _) (by positivity)
        _ = M_chi1 * (3 : ℝ) ^ p * M := by ring

lemma integral_norm_annRem_le (p : ℕ) (a : Fin 3) {ψ : EuclVec → ℂ} (hψ : Continuous ψ)
    {M0 : ℝ} (hM0 : 0 ≤ M0) (h0 : ∀ w : EuclVec, ‖w‖ = 1 → ‖ψ w‖ ≤ M0) :
    ∫ z : EuclVec, ‖annRem p a ψ z‖ ≤ 216 * M_chi1 * (3 : ℝ) ^ p * M0 := by
  have hint := (annRem_integrable p a hψ).norm
  have hdom : Integrable ((Metric.closedBall (0 : EuclVec) 3).indicator
      (fun _ => M_chi1 * (3 : ℝ) ^ p * M0)) volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (hs := measure_closedBall_lt_top.ne))
  have hle : ∫ z : EuclVec, ‖annRem p a ψ z‖ ≤
      ∫ z : EuclVec, (Metric.closedBall (0 : EuclVec) 3).indicator
        (fun _ => M_chi1 * (3 : ℝ) ^ p * M0) z := by
    refine integral_mono hint hdom fun z => ?_
    by_cases hlt : ‖z‖ < 2
    · rw [annRem_eq_zero_of_lt_two p a ψ hlt, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => by have := M_chi1_pos; positivity) _
    · push Not at hlt
      by_cases hgt : 3 < ‖z‖
      · rw [annRem_eq_zero_of_gt_three p a ψ hgt, norm_zero]
        exact Set.indicator_nonneg (fun _ _ => by have := M_chi1_pos; positivity) _
      · push Not at hgt
        have hmem : z ∈ Metric.closedBall (0 : EuclVec) 3 := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hgt
        rw [Set.indicator_of_mem hmem]
        have hz_pos : 0 < ‖z‖ := by linarith
        have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
        have hunit : ‖‖z‖⁻¹ • z‖ = 1 := by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz_pos.ne']
        have hpow : ‖z‖ ^ ((p : ℤ) - 2) ≤ (3 : ℝ) ^ p := by
          rw [zpow_sub₀ hz_pos.ne', zpow_natCast, zpow_two, ← sq, div_le_iff₀ (sq_pos_of_pos hz_pos)]
          have h1 : ‖z‖ ^ p ≤ (3 : ℝ) ^ p := pow_le_pow_left₀ hz_pos.le hgt p
          have h2 : (1 : ℝ) ≤ ‖z‖ ^ 2 := by nlinarith
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) p]
        have hrat : |z a / ‖z‖| ≤ 1 := by
          rw [abs_div, abs_of_pos hz_pos, div_le_one hz_pos]
          exact norm_apply_le_norm_euclVec z a
        unfold annRem
        simp only [hz_ne, ↓reduceIte]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_nonneg (zpow_nonneg hz_pos.le _)]
        have := M_chi1_pos
        calc
          |deriv chi ‖z‖| * ‖z‖ ^ ((p : ℤ) - 2) * |z a / ‖z‖| * ‖ψ (‖z‖⁻¹ • z)‖
              ≤ (M_chi1 * (3 : ℝ) ^ p * 1) * M0 :=
                mul_le_mul (mul_le_mul (mul_le_mul (deriv_chi_abs_le ‖z‖) hpow (zpow_nonneg hz_pos.le _) (by positivity))
                  hrat (abs_nonneg _) (by positivity)) (h0 _ hunit) (norm_nonneg _) (by positivity)
          _ = M_chi1 * (3 : ℝ) ^ p * M0 := by ring
  refine hle.trans ?_
  rw [integral_indicator measurableSet_closedBall, setIntegral_const, Measure.real_def, smul_eq_mul]
  have hv := volume_closedBall_three_le
  have := M_chi1_pos
  calc
    (volume (Metric.closedBall (0 : EuclVec) 3)).toReal * (M_chi1 * (3 : ℝ) ^ p * M0)
        ≤ 216 * (M_chi1 * (3 : ℝ) ^ p * M0) :=
          mul_le_mul_of_nonneg_right hv (by positivity)
    _ = 216 * M_chi1 * (3 : ℝ) ^ p * M0 := by ring

lemma norm_fourier_annRem_deriv_bound {p : ℕ} (hp : p ≤ 3) (a b : Fin 3)
    {ψ : EuclVec → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    {M0 M1 : ℝ} (hM0 : 0 ≤ M0) (hM1 : 0 ≤ M1)
    (h0 : ∀ w : EuclVec, ‖w‖ = 1 → ‖ψ w‖ ≤ M0)
    (h1 : ∀ c : Fin 3, ∀ w : EuclVec, ‖w‖ = 1 → ‖pderivE c ψ w‖ ≤ M1)
    (ζ : EuclVec) :
    2 * π * |ζ b| * ‖𝓕 (annRem p a ψ) ζ‖ ≤
      216 * (M_chi2 + 3 * M_chi1) * (3 : ℝ) ^ p * (M0 + 4 * M1) := by
  let G : EuclVec → ℂ := fun z =>
    if z = 0 then 0
    else
      ((deriv (deriv chi) ‖z‖ * (z b / ‖z‖) * ‖z‖ ^ ((p : ℤ) - 2) * (z a / ‖z‖) +
        deriv chi ‖z‖ * (((p : ℝ) - 3) * ‖z‖ ^ ((p : ℤ) - 3) * (z b / ‖z‖) * (z a / ‖z‖) +
          ‖z‖ ^ ((p : ℤ) - 3) * (if a = b then 1 else 0)) : ℝ) : ℂ) * ψ (‖z‖⁻¹ • z) +
      ((deriv chi ‖z‖ * ‖z‖ ^ ((p : ℤ) - 3) * (z a / ‖z‖) : ℝ) : ℂ) *
        (pderivE b ψ (‖z‖⁻¹ • z) - ∑ c : Fin 3, (((‖z‖⁻¹ • z) b * (‖z‖⁻¹ • z) c : ℝ) : ℂ) * pderivE c ψ (‖z‖⁻¹ • z))
  have hG_lt2 : ∀ z : EuclVec, ‖z‖ < 2 → G z = 0 := fun z hz => by
    dsimp only [G]
    by_cases h0' : z = 0
    · simp [h0']
    · simp only [h0', ↓reduceIte]
      have h1' := deriv_chi_eq_zero_of_lt_two (by rw [abs_of_nonneg (norm_nonneg z)]; exact hz)
      have h2' := deriv_deriv_chi_eq_zero_of_lt_two (by rw [abs_of_nonneg (norm_nonneg z)]; exact hz)
      simp [h1', h2']
  have hG_gt3 : ∀ z : EuclVec, 3 < ‖z‖ → G z = 0 := fun z hz => by
    dsimp only [G]
    by_cases h0' : z = 0
    · simp [h0']
    · simp only [h0', ↓reduceIte]
      have h1' := deriv_chi_eq_zero_of_gt_three (by rw [abs_of_nonneg (norm_nonneg z)]; exact hz)
      have h2' := deriv_deriv_chi_eq_zero_of_gt_three (by rw [abs_of_nonneg (norm_nonneg z)]; exact hz)
      simp [h1', h2']
  have hG_bound : ∀ z : EuclVec, ‖G z‖ ≤ (M_chi2 + 3 * M_chi1) * (3 : ℝ) ^ p * (M0 + 4 * M1) := fun z => by
    have := M_chi1_pos; have := M_chi2_pos
    by_cases hlt : ‖z‖ < 2
    · rw [hG_lt2 z hlt, norm_zero]; positivity
    · push Not at hlt
      by_cases hgt : 3 < ‖z‖
      · rw [hG_gt3 z hgt, norm_zero]; positivity
      · push Not at hgt
        have hz_pos : 0 < ‖z‖ := by linarith
        have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
        set u : EuclVec := ‖z‖⁻¹ • z
        have hu_norm : ‖u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz_pos.ne']
        have hza : |z a / ‖z‖| ≤ 1 := by
          rw [abs_div, abs_of_pos hz_pos, div_le_one hz_pos]; exact norm_apply_le_norm_euclVec z a
        have hzb : |z b / ‖z‖| ≤ 1 := by
          rw [abs_div, abs_of_pos hz_pos, div_le_one hz_pos]; exact norm_apply_le_norm_euclVec z b
        have hpow2 : ‖z‖ ^ ((p : ℤ) - 2) ≤ (3 : ℝ) ^ p := by
          rw [zpow_sub₀ hz_pos.ne', zpow_natCast, zpow_two, ← sq, div_le_iff₀ (sq_pos_of_pos hz_pos)]
          have h1' : ‖z‖ ^ p ≤ (3 : ℝ) ^ p := pow_le_pow_left₀ hz_pos.le hgt p
          have h2' : (1 : ℝ) ≤ ‖z‖ ^ 2 := by nlinarith
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) p]
        have hpow3 : ‖z‖ ^ ((p : ℤ) - 3) ≤ (3 : ℝ) ^ p / 2 := by
          have heq : ‖z‖ ^ ((p : ℤ) - 3) = ‖z‖ ^ ((p : ℤ) - 2) / ‖z‖ := by
            rw [div_eq_mul_inv, ← zpow_neg_one, ← zpow_add₀ hz_pos.ne']; congr 1; omega
          rw [heq]
          exact div_le_div₀ (by positivity) hpow2 (by norm_num) hlt
        have hp3_abs : |(p : ℝ) - 3| ≤ 3 := by
          rw [abs_le]
          have hp' : (p : ℝ) ≤ 3 := Nat.cast_le.mpr hp
          have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
          constructor <;> linarith
        have hcoef1 : |deriv (deriv chi) ‖z‖ * (z b / ‖z‖) * ‖z‖ ^ ((p : ℤ) - 2) * (z a / ‖z‖) +
            deriv chi ‖z‖ * (((p : ℝ) - 3) * ‖z‖ ^ ((p : ℤ) - 3) * (z b / ‖z‖) * (z a / ‖z‖) +
              ‖z‖ ^ ((p : ℤ) - 3) * (if a = b then 1 else 0))| ≤ (M_chi2 + 3 * M_chi1) * (3 : ℝ) ^ p := by
          refine (abs_add_le _ _).trans ?_
          have t1 : |deriv (deriv chi) ‖z‖ * (z b / ‖z‖) * ‖z‖ ^ ((p : ℤ) - 2) * (z a / ‖z‖)| ≤ M_chi2 * (3 : ℝ) ^ p := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (zpow_nonneg hz_pos.le _)]
            calc
              |deriv (deriv chi) ‖z‖| * |z b / ‖z‖| * ‖z‖ ^ ((p : ℤ) - 2) * |z a / ‖z‖|
                  ≤ (M_chi2 * 1 * (3 : ℝ) ^ p) * 1 :=
                    mul_le_mul (mul_le_mul (mul_le_mul (deriv_deriv_chi_abs_le ‖z‖) hzb (abs_nonneg _) (by positivity))
                      hpow2 (zpow_nonneg hz_pos.le _) (by positivity)) hza (abs_nonneg _) (by positivity)
              _ = M_chi2 * (3 : ℝ) ^ p := by ring
          have t2 : |deriv chi ‖z‖ * (((p : ℝ) - 3) * ‖z‖ ^ ((p : ℤ) - 3) * (z b / ‖z‖) * (z a / ‖z‖) +
              ‖z‖ ^ ((p : ℤ) - 3) * (if a = b then 1 else 0))| ≤ 2 * M_chi1 * (3 : ℝ) ^ p := by
            rw [abs_mul]
            have hmid : |((p : ℝ) - 3) * ‖z‖ ^ ((p : ℤ) - 3) * (z b / ‖z‖) * (z a / ‖z‖) +
                ‖z‖ ^ ((p : ℤ) - 3) * (if a = b then 1 else 0)| ≤ 2 * (3 : ℝ) ^ p := by
              refine (abs_add_le _ _).trans ?_
              have s1 : |((p : ℝ) - 3) * ‖z‖ ^ ((p : ℤ) - 3) * (z b / ‖z‖) * (z a / ‖z‖)| ≤ 3 * ((3 : ℝ) ^ p / 2) := by
                rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (zpow_nonneg hz_pos.le _)]
                calc
                  |(p : ℝ) - 3| * ‖z‖ ^ ((p : ℤ) - 3) * |z b / ‖z‖| * |z a / ‖z‖|
                      ≤ (3 * ((3 : ℝ) ^ p / 2) * 1) * 1 :=
                        mul_le_mul (mul_le_mul (mul_le_mul hp3_abs hpow3 (zpow_nonneg hz_pos.le _) (by norm_num))
                          hzb (abs_nonneg _) (by positivity)) hza (abs_nonneg _) (by positivity)
                  _ = 3 * ((3 : ℝ) ^ p / 2) := by ring
              have s2 : |‖z‖ ^ ((p : ℤ) - 3) * (if a = b then (1 : ℝ) else 0)| ≤ (3 : ℝ) ^ p / 2 := by
                rw [abs_mul, abs_of_nonneg (zpow_nonneg hz_pos.le _)]
                have hi : |(if a = b then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
                simpa using mul_le_mul hpow3 hi (abs_nonneg _) (by positivity)
              linarith
            calc
              |deriv chi ‖z‖| * _ ≤ M_chi1 * (2 * (3 : ℝ) ^ p) :=
                mul_le_mul (deriv_chi_abs_le ‖z‖) hmid (abs_nonneg _) (by positivity)
              _ = 2 * M_chi1 * (3 : ℝ) ^ p := by ring
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) p]
        have hcoef2 : |deriv chi ‖z‖ * ‖z‖ ^ ((p : ℤ) - 3) * (z a / ‖z‖)| ≤ M_chi1 * (3 : ℝ) ^ p := by
          rw [abs_mul, abs_mul, abs_of_nonneg (zpow_nonneg hz_pos.le _)]
          calc
            |deriv chi ‖z‖| * ‖z‖ ^ ((p : ℤ) - 3) * |z a / ‖z‖|
                ≤ (M_chi1 * ((3 : ℝ) ^ p / 2)) * 1 :=
                  mul_le_mul (mul_le_mul (deriv_chi_abs_le ‖z‖) hpow3 (zpow_nonneg hz_pos.le _) (by positivity))
                    hza (abs_nonneg _) (by positivity)
            _ ≤ M_chi1 * (3 : ℝ) ^ p := by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) p]
        have hd_u : ‖pderivE b ψ u - ∑ c : Fin 3, ((u b * u c : ℝ) : ℂ) * pderivE c ψ u‖ ≤ 4 * M1 := by
          have hsum3 : ‖∑ c : Fin 3, ((u b * u c : ℝ) : ℂ) * pderivE c ψ u‖ ≤ 3 * M1 := by
            refine (norm_sum_le _ _).trans ?_
            have hub : |u b| ≤ 1 := by simpa [hu_norm] using norm_apply_le_norm_euclVec u b
            calc
              ∑ c : Fin 3, ‖((u b * u c : ℝ) : ℂ) * pderivE c ψ u‖
                  ≤ ∑ _c : Fin 3, M1 := Finset.sum_le_sum fun c _ => by
                    have huc : |u c| ≤ 1 := by simpa [hu_norm] using norm_apply_le_norm_euclVec u c
                    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
                    calc
                      |u b| * |u c| * ‖pderivE c ψ u‖ ≤ (1 * 1) * M1 :=
                        mul_le_mul (mul_le_mul hub huc (abs_nonneg _) zero_le_one) (h1 c u hu_norm) (norm_nonneg _) (by norm_num)
                      _ = M1 := by ring
              _ = 3 * M1 := by simp
          exact ((norm_sub_le _ _).trans (add_le_add (h1 b u hu_norm) hsum3)).trans_eq (by ring)
        dsimp only [G]
        simp only [hz_ne, ↓reduceIte]
        refine (norm_add_le _ _).trans ?_
        have hn1 : ‖((deriv (deriv chi) ‖z‖ * (z b / ‖z‖) * ‖z‖ ^ ((p : ℤ) - 2) * (z a / ‖z‖) +
            deriv chi ‖z‖ * (((p : ℝ) - 3) * ‖z‖ ^ ((p : ℤ) - 3) * (z b / ‖z‖) * (z a / ‖z‖) +
              ‖z‖ ^ ((p : ℤ) - 3) * (if a = b then 1 else 0)) : ℝ) : ℂ) * ψ u‖ ≤
            (M_chi2 + 3 * M_chi1) * (3 : ℝ) ^ p * M0 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul hcoef1 (h0 u hu_norm) (norm_nonneg _) (by positivity)
        have hn2 : ‖((deriv chi ‖z‖ * ‖z‖ ^ ((p : ℤ) - 3) * (z a / ‖z‖) : ℝ) : ℂ) *
            (pderivE b ψ u - ∑ c : Fin 3, ((u b * u c : ℝ) : ℂ) * pderivE c ψ u)‖ ≤
            (M_chi2 + 3 * M_chi1) * (3 : ℝ) ^ p * (4 * M1) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hc2' : |deriv chi ‖z‖ * ‖z‖ ^ ((p : ℤ) - 3) * (z a / ‖z‖)| ≤ (M_chi2 + 3 * M_chi1) * (3 : ℝ) ^ p :=
            hcoef2.trans (by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) p])
          exact mul_le_mul hc2' hd_u (norm_nonneg _) (by positivity)
        linarith
  have hG_int : Integrable G volume := by
    have hmeas : Measurable G := by
      unfold G
      refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
      have hmn : Measurable (fun z : EuclVec => ‖z‖) := continuous_norm.measurable
      have hmu : Measurable (fun z : EuclVec => ‖z‖⁻¹ • z) := hmn.inv.smul measurable_id
      have hm1 : Measurable (fun z : EuclVec => deriv chi ‖z‖) :=
        (chi_contDiff.continuous_deriv (by simp)).measurable.comp hmn
      have hm2 : Measurable (fun z : EuclVec => deriv (deriv chi) ‖z‖) :=
        (deriv_chi_contDiff.continuous_deriv (by simp)).measurable.comp hmn
      have hma : Measurable (fun z : EuclVec => z a / ‖z‖) := (contDiff_euclCoord_real a).continuous.measurable.div hmn
      have hmb : Measurable (fun z : EuclVec => z b / ‖z‖) := (contDiff_euclCoord_real b).continuous.measurable.div hmn
      have hterm1 : Measurable (fun z : EuclVec =>
          ((deriv (deriv chi) ‖z‖ * (z b / ‖z‖) * ‖z‖ ^ ((p : ℤ) - 2) * (z a / ‖z‖) +
            deriv chi ‖z‖ * (((p : ℝ) - 3) * ‖z‖ ^ ((p : ℤ) - 3) * (z b / ‖z‖) * (z a / ‖z‖) +
              ‖z‖ ^ ((p : ℤ) - 3) * (if a = b then 1 else 0)) : ℝ) : ℂ) * ψ (‖z‖⁻¹ • z)) :=
        (Complex.continuous_ofReal.measurable.comp
          ((((hm2.mul hmb).mul (hmn.pow_const _)).mul hma).add
            (hm1.mul (((((measurable_const.mul (hmn.pow_const _)).mul hmb).mul hma)).add
              ((hmn.pow_const _).mul measurable_const))))).mul (hψ.continuous.measurable.comp hmu)
      have hterm2 : Measurable (fun z : EuclVec =>
          ((deriv chi ‖z‖ * ‖z‖ ^ ((p : ℤ) - 3) * (z a / ‖z‖) : ℝ) : ℂ) *
            (pderivE b ψ (‖z‖⁻¹ • z) - ∑ c : Fin 3, (((‖z‖⁻¹ • z) b * (‖z‖⁻¹ • z) c : ℝ) : ℂ) * pderivE c ψ (‖z‖⁻¹ • z))) :=
        (Complex.continuous_ofReal.measurable.comp ((hm1.mul (hmn.pow_const _)).mul hma)).mul
          (((pderivE_contDiff hψ b).continuous.measurable.comp hmu).sub
            (Finset.measurable_sum Finset.univ fun c _ =>
              (Complex.continuous_ofReal.measurable.comp
                (((contDiff_euclCoord_real b).continuous.measurable.comp hmu).mul
                  ((contDiff_euclCoord_real c).continuous.measurable.comp hmu))).mul
                ((pderivE_contDiff hψ c).continuous.measurable.comp hmu)))
      exact hterm1.add hterm2
    have hdom : Integrable ((Metric.closedBall (0 : EuclVec) 3).indicator
        (fun _ => (M_chi2 + 3 * M_chi1) * (3 : ℝ) ^ p * (M0 + 4 * M1))) volume :=
      (integrable_indicator_iff measurableSet_closedBall).mpr
        (integrableOn_const (hs := measure_closedBall_lt_top.ne))
    refine hdom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    by_cases hgt : 3 < ‖z‖
    · rw [hG_gt3 z hgt, norm_zero]
      have hnm : z ∉ Metric.closedBall (0 : EuclVec) 3 := by
        simp only [Metric.mem_closedBall, dist_zero_right, not_le]; exact hgt
      rw [Set.indicator_of_notMem hnm]
    · push Not at hgt
      have hm : z ∈ Metric.closedBall (0 : EuclVec) 3 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hgt
      rw [Set.indicator_of_mem hm]
      exact hG_bound z
  have hderiv : ∀ z : EuclVec, z ≠ 0 → HasDerivAt (fun t : ℝ => annRem p a ψ (z + t • e3 b)) (G z) 0 := fun z hz => by
    have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have h0n : ‖z‖ = ‖z + (0 : ℝ) • e3 b‖ := by simp
    have hne_near : ∀ᶠ t in 𝓝 (0 : ℝ), z + t • e3 b ≠ 0 := by
      have hopen : IsOpen { t : ℝ | z + t • e3 b ≠ 0 } :=
        isOpen_ne.preimage (continuous_const.add (continuous_id.smul continuous_const))
      exact hopen.mem_nhds (by simpa using hz)
    have hev : (fun t : ℝ => annRem p a ψ (z + t • e3 b)) =ᶠ[𝓝 (0 : ℝ)]
        fun t => ((deriv chi ‖z + t • e3 b‖ * (‖z + t • e3 b‖ ^ ((p : ℤ) - 3) * (z + t • e3 b) a) : ℝ) : ℂ) *
          ψ (‖z + t • e3 b‖⁻¹ • (z + t • e3 b)) :=
      hne_near.mono fun t ht => by
        dsimp only
        have ht_pos : 0 < ‖z + t • e3 b‖ := norm_pos_iff.mpr ht
        unfold annRem
        simp only [ht, ↓reduceIte]
        congr 2
        have hp_eq : ‖z + t • e3 b‖ ^ ((p : ℤ) - 2) * ((z + t • e3 b) a / ‖z + t • e3 b‖) =
            ‖z + t • e3 b‖ ^ ((p : ℤ) - 3) * (z + t • e3 b) a := by
          have hzpow_step : ‖z + t • e3 b‖ ^ ((p : ℤ) - 2) * ‖z + t • e3 b‖⁻¹ = ‖z + t • e3 b‖ ^ ((p : ℤ) - 3) := by
            rw [← zpow_neg_one, ← zpow_add₀ ht_pos.ne']; congr 1; omega
          calc
            ‖z + t • e3 b‖ ^ ((p : ℤ) - 2) * ((z + t • e3 b) a / ‖z + t • e3 b‖)
                = (‖z + t • e3 b‖ ^ ((p : ℤ) - 2) * ‖z + t • e3 b‖⁻¹) * (z + t • e3 b) a := by
                  rw [div_eq_mul_inv]; ring
            _ = ‖z + t • e3 b‖ ^ ((p : ℤ) - 3) * (z + t • e3 b) a := by rw [hzpow_step]
        rw [mul_assoc, hp_eq]
    have hd_n := hasDerivAt_norm_shift hz b
    have hd_dchi : HasDerivAt (fun t : ℝ => deriv chi ‖z + t • e3 b‖) (deriv (deriv chi) ‖z‖ * (z b / ‖z‖)) 0 := by
      have h1 := (deriv_chi_contDiff.differentiable (by simp) ‖z‖).hasDerivAt
      simpa [Function.comp_def] using h1.comp_of_eq 0 hd_n h0n
    have hd_pow3 : HasDerivAt (fun t : ℝ => ‖z + t • e3 b‖ ^ ((p : ℤ) - 3))
        (((p : ℝ) - 3) * ‖z‖ ^ ((p : ℤ) - 4) * (z b / ‖z‖)) 0 := by
      have h1 := hasDerivAt_zpow ((p : ℤ) - 3) ‖z‖ (Or.inl hpos.ne')
      have hc := h1.comp_of_eq 0 hd_n h0n
      have hexp : ((p : ℤ) - 3) - 1 = (p : ℤ) - 4 := by omega
      have hcast : (((p : ℤ) - 3 : ℤ) : ℝ) = (p : ℝ) - 3 := by push_cast; ring
      simpa [Function.comp_def, hexp, hcast] using hc
    have hd_za : HasDerivAt (fun t : ℝ => (z + t • e3 b) a) (if a = b then 1 else 0) 0 := by
      have harg : (fun t : ℝ => (z + t • e3 b) a) = fun t => z a + t * (if a = b then 1 else 0) := by
        funext t; simp [PiLp.add_apply, PiLp.smul_apply, e3_apply]
      rw [harg]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (if a = b then (1 : ℝ) else 0)).const_add (z a)
    have hd_fac : HasDerivAt (fun t : ℝ => ‖z + t • e3 b‖ ^ ((p : ℤ) - 3) * (z + t • e3 b) a)
        ((((p : ℝ) - 3) * ‖z‖ ^ ((p : ℤ) - 4) * (z b / ‖z‖)) * z a +
          ‖z‖ ^ ((p : ℤ) - 3) * (if a = b then 1 else 0)) 0 := by
      simpa using hd_pow3.fun_mul hd_za
    have hd_rad_r : HasDerivAt
        (fun t : ℝ => deriv chi ‖z + t • e3 b‖ * (‖z + t • e3 b‖ ^ ((p : ℤ) - 3) * (z + t • e3 b) a))
        (deriv (deriv chi) ‖z‖ * (z b / ‖z‖) * (‖z‖ ^ ((p : ℤ) - 3) * z a) +
          deriv chi ‖z‖ * ((((p : ℝ) - 3) * ‖z‖ ^ ((p : ℤ) - 4) * (z b / ‖z‖)) * z a +
            ‖z‖ ^ ((p : ℤ) - 3) * (if a = b then 1 else 0))) 0 := by
      simpa using hd_dchi.fun_mul hd_fac
    have hd_rad : HasDerivAt
        (fun t : ℝ => ((deriv chi ‖z + t • e3 b‖ * (‖z + t • e3 b‖ ^ ((p : ℤ) - 3) * (z + t • e3 b) a) : ℝ) : ℂ))
        ((deriv (deriv chi) ‖z‖ * (z b / ‖z‖) * (‖z‖ ^ ((p : ℤ) - 3) * z a) +
          deriv chi ‖z‖ * ((((p : ℝ) - 3) * ‖z‖ ^ ((p : ℤ) - 4) * (z b / ‖z‖)) * z a +
            ‖z‖ ^ ((p : ℤ) - 3) * (if a = b then 1 else 0)) : ℝ) : ℂ) 0 :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hd_rad_r
    set u : EuclVec := ‖z‖⁻¹ • z
    have h0u : ‖z + (0 : ℝ) • e3 b‖⁻¹ • (z + (0 : ℝ) • e3 b) = u := by simp [u]
    have hd_ψ : HasDerivAt (fun t : ℝ => ψ (‖z + t • e3 b‖⁻¹ • (z + t • e3 b)))
        (fderiv ℝ ψ u (‖z‖⁻¹ • (e3 b - (z b / ‖z‖) • u))) 0 := by
      have hfd : HasFDerivAt ψ (fderiv ℝ ψ u) (‖z + (0 : ℝ) • e3 b‖⁻¹ • (z + (0 : ℝ) • e3 b)) := by
        rw [h0u]; exact (hψ.differentiable (by simp) u).hasFDerivAt
      exact hfd.comp_hasDerivAt 0 (hasDerivAt_unit_shift hz b)
    have hprod := (hd_rad.fun_mul hd_ψ).congr_of_eventuallyEq hev
    have hu_b : u b = z b / ‖z‖ := by simp [u, PiLp.smul_apply, div_eq_inv_mul]
    have hfd_eq : fderiv ℝ ψ u (‖z‖⁻¹ • (e3 b - (z b / ‖z‖) • u)) =
        ((‖z‖⁻¹ : ℝ) : ℂ) * (pderivE b ψ u - ∑ c : Fin 3, ((u b * u c : ℝ) : ℂ) * pderivE c ψ u) := by
      rw [map_smul, Complex.real_smul, map_sub, map_smul, Complex.real_smul,
          fderiv_eq_sum_pderivE u u, Finset.mul_sum]
      congr 1
      unfold pderivE
      congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← hu_b]; push_cast; ring
    have hp32 : ‖z‖ ^ ((p : ℤ) - 3) * z a = ‖z‖ ^ ((p : ℤ) - 2) * (z a / ‖z‖) := by
      have : ‖z‖ ^ ((p : ℤ) - 2) * ‖z‖⁻¹ = ‖z‖ ^ ((p : ℤ) - 3) := by
        rw [← zpow_neg_one, ← zpow_add₀ hpos.ne']; congr 1; omega
      rw [div_eq_mul_inv, mul_comm (z a), ← mul_assoc, this]
    have hp43 : ‖z‖ ^ ((p : ℤ) - 4) * z a = ‖z‖ ^ ((p : ℤ) - 3) * (z a / ‖z‖) := by
      have : ‖z‖ ^ ((p : ℤ) - 3) * ‖z‖⁻¹ = ‖z‖ ^ ((p : ℤ) - 4) := by
        rw [← zpow_neg_one, ← zpow_add₀ hpos.ne']; congr 1; omega
      rw [div_eq_mul_inv, mul_comm (z a), ← mul_assoc, this]
    have hval :
        ((deriv (deriv chi) ‖z‖ * (z b / ‖z‖) * (‖z‖ ^ ((p : ℤ) - 3) * z a) +
          deriv chi ‖z‖ * ((((p : ℝ) - 3) * ‖z‖ ^ ((p : ℤ) - 4) * (z b / ‖z‖)) * z a +
            ‖z‖ ^ ((p : ℤ) - 3) * (if a = b then 1 else 0)) : ℝ) : ℂ) *
          ψ (‖z + (0 : ℝ) • e3 b‖⁻¹ • (z + (0 : ℝ) • e3 b)) +
        ((deriv chi ‖z + (0 : ℝ) • e3 b‖ *
            (‖z + (0 : ℝ) • e3 b‖ ^ ((p : ℤ) - 3) * (z + (0 : ℝ) • e3 b) a) : ℝ) : ℂ) *
          fderiv ℝ ψ u (‖z‖⁻¹ • (e3 b - (z b / ‖z‖) • u)) = G z := by
      simp only [zero_smul, add_zero]
      rw [hfd_eq]
      dsimp only [G]
      simp only [hz, ↓reduceIte]
      have h1_r : deriv (deriv chi) ‖z‖ * (z b / ‖z‖) * (‖z‖ ^ ((p : ℤ) - 3) * z a) =
          deriv (deriv chi) ‖z‖ * (z b / ‖z‖) * ‖z‖ ^ ((p : ℤ) - 2) * (z a / ‖z‖) := by
        rw [hp32]; ring
      have h2_r : (((p : ℝ) - 3) * ‖z‖ ^ ((p : ℤ) - 4) * (z b / ‖z‖)) * z a =
          ((p : ℝ) - 3) * ‖z‖ ^ ((p : ℤ) - 3) * (z b / ‖z‖) * (z a / ‖z‖) := by
        calc
          (((p : ℝ) - 3) * ‖z‖ ^ ((p : ℤ) - 4) * (z b / ‖z‖)) * z a
              = ((p : ℝ) - 3) * (‖z‖ ^ ((p : ℤ) - 4) * z a) * (z b / ‖z‖) := by ring
          _ = ((p : ℝ) - 3) * (‖z‖ ^ ((p : ℤ) - 3) * (z a / ‖z‖)) * (z b / ‖z‖) := by rw [hp43]
          _ = _ := by ring
      have h3_c : ((deriv chi ‖z‖ * (‖z‖ ^ ((p : ℤ) - 3) * z a) : ℝ) : ℂ) * ((‖z‖⁻¹ : ℝ) : ℂ) =
          ((deriv chi ‖z‖ * ‖z‖ ^ ((p : ℤ) - 3) * (z a / ‖z‖) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul]; congr 1; rw [div_eq_mul_inv]; ring
      rw [h1_r, h2_r, ← mul_assoc ((deriv chi ‖z‖ * (‖z‖ ^ ((p : ℤ) - 3) * z a) : ℝ) : ℂ), h3_c]
    rwa [hval] at hprod
  have hibp := fourier_pderiv_of_punctured
    (fun z hz => annRem_eq_zero_of_gt_three p a ψ hz)
    (annRem_integrable p a hψ.continuous) hG_int hderiv ζ
  have hnorm_eq : 2 * π * |ζ b| * ‖𝓕 (annRem p a ψ) ζ‖ = ‖𝓕 G ζ‖ := by
    rw [← hibp, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
        abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
  rw [hnorm_eq]
  refine (Real.norm_fourier_le_integral_norm G ζ).trans ?_
  have hdom : Integrable ((Metric.closedBall (0 : EuclVec) 3).indicator
      (fun _ => (M_chi2 + 3 * M_chi1) * (3 : ℝ) ^ p * (M0 + 4 * M1))) volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (hs := measure_closedBall_lt_top.ne))
  have hle : ∫ z : EuclVec, ‖G z‖ ≤
      ∫ z : EuclVec, (Metric.closedBall (0 : EuclVec) 3).indicator
        (fun _ => (M_chi2 + 3 * M_chi1) * (3 : ℝ) ^ p * (M0 + 4 * M1)) z := by
    refine integral_mono hG_int.norm hdom fun z => ?_
    by_cases hgt : 3 < ‖z‖
    · rw [hG_gt3 z hgt, norm_zero]
      have hnm : z ∉ Metric.closedBall (0 : EuclVec) 3 := by
        simp only [Metric.mem_closedBall, dist_zero_right, not_le]; exact hgt
      rw [Set.indicator_of_notMem hnm]
    · push Not at hgt
      have hm : z ∈ Metric.closedBall (0 : EuclVec) 3 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hgt
      rw [Set.indicator_of_mem hm]
      exact hG_bound z
  refine hle.trans ?_
  rw [integral_indicator measurableSet_closedBall, setIntegral_const, Measure.real_def, smul_eq_mul]
  have := M_chi1_pos; have := M_chi2_pos
  calc
    (volume (Metric.closedBall (0 : EuclVec) 3)).toReal *
        ((M_chi2 + 3 * M_chi1) * (3 : ℝ) ^ p * (M0 + 4 * M1))
        ≤ 216 * ((M_chi2 + 3 * M_chi1) * (3 : ℝ) ^ p * (M0 + 4 * M1)) :=
          mul_le_mul_of_nonneg_right volume_closedBall_three_le (by positivity)
    _ = 216 * (M_chi2 + 3 * M_chi1) * (3 : ℝ) ^ p * (M0 + 4 * M1) := by ring

def C_ann : ℝ := 216 * M_chi1 + 12 * (216 * (M_chi2 + 3 * M_chi1)) / (2 * π)

lemma C_ann_pos : 0 < C_ann := by
  have := M_chi1_pos; have := M_chi2_pos; unfold C_ann; positivity

lemma norm_fourier_annRem_le {p : ℕ} (hp : p ≤ 3) (a : Fin 3)
    {ψ : EuclVec → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    {M0 M1 : ℝ} (hM0 : 0 ≤ M0) (hM1 : 0 ≤ M1)
    (h0 : ∀ w : EuclVec, ‖w‖ = 1 → ‖ψ w‖ ≤ M0)
    (h1 : ∀ c : Fin 3, ∀ w : EuclVec, ‖w‖ = 1 → ‖pderivE c ψ w‖ ≤ M1)
    (ζ : EuclVec) :
    (1 + ‖ζ‖) * ‖𝓕 (annRem p a ψ) ζ‖ ≤ C_ann * (3 : ℝ) ^ p * (M0 + M1) := by
  have h1_b : ‖𝓕 (annRem p a ψ) ζ‖ ≤ 216 * M_chi1 * (3 : ℝ) ^ p * M0 :=
    (Real.norm_fourier_le_integral_norm _ ζ).trans (integral_norm_annRem_le p a hψ.continuous hM0 h0)
  have hsum : 2 * π * ‖ζ‖ * ‖𝓕 (annRem p a ψ) ζ‖ ≤
      3 * (216 * (M_chi2 + 3 * M_chi1) * (3 : ℝ) ^ p * (M0 + 4 * M1)) := by
    have hle := norm_le_sum_abs_euclVec ζ
    calc
      2 * π * ‖ζ‖ * ‖𝓕 (annRem p a ψ) ζ‖
          ≤ 2 * π * (∑ b : Fin 3, |ζ b|) * ‖𝓕 (annRem p a ψ) ζ‖ := by
            gcongr
      _ = ∑ b : Fin 3, 2 * π * |ζ b| * ‖𝓕 (annRem p a ψ) ζ‖ := by
            rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ ∑ _b : Fin 3, 216 * (M_chi2 + 3 * M_chi1) * (3 : ℝ) ^ p * (M0 + 4 * M1) :=
            Finset.sum_le_sum fun b _ => norm_fourier_annRem_deriv_bound hp a b hψ hM0 hM1 h0 h1 ζ
      _ = 3 * (216 * (M_chi2 + 3 * M_chi1) * (3 : ℝ) ^ p * (M0 + 4 * M1)) := by simp
  have h2_b : ‖ζ‖ * ‖𝓕 (annRem p a ψ) ζ‖ ≤
      (12 * (216 * (M_chi2 + 3 * M_chi1)) / (2 * π)) * (3 : ℝ) ^ p * (M0 + M1) := by
    have h2pi : (0 : ℝ) < 2 * π := by positivity
    have hM : 3 * (M0 + 4 * M1) ≤ 12 * (M0 + M1) := by linarith
    have := M_chi1_pos; have := M_chi2_pos
    have hstep : 2 * π * (‖ζ‖ * ‖𝓕 (annRem p a ψ) ζ‖) ≤
        2 * π * ((12 * (216 * (M_chi2 + 3 * M_chi1)) / (2 * π)) * (3 : ℝ) ^ p * (M0 + M1)) := by
      have hrew : 2 * π * (‖ζ‖ * ‖𝓕 (annRem p a ψ) ζ‖) = 2 * π * ‖ζ‖ * ‖𝓕 (annRem p a ψ) ζ‖ := by ring
      rw [hrew]
      refine hsum.trans ?_
      have : 3 * (216 * (M_chi2 + 3 * M_chi1) * (3 : ℝ) ^ p * (M0 + 4 * M1)) =
          216 * (M_chi2 + 3 * M_chi1) * (3 : ℝ) ^ p * (3 * (M0 + 4 * M1)) := by ring
      rw [this]
      calc
        216 * (M_chi2 + 3 * M_chi1) * (3 : ℝ) ^ p * (3 * (M0 + 4 * M1))
            ≤ 216 * (M_chi2 + 3 * M_chi1) * (3 : ℝ) ^ p * (12 * (M0 + M1)) :=
              mul_le_mul_of_nonneg_left hM (by positivity)
        _ = 2 * π * ((12 * (216 * (M_chi2 + 3 * M_chi1)) / (2 * π)) * (3 : ℝ) ^ p * (M0 + M1)) := by
              field_simp [h2pi.ne']
    exact le_of_mul_le_mul_left hstep h2pi
  have hsplit : (1 + ‖ζ‖) * ‖𝓕 (annRem p a ψ) ζ‖ = ‖𝓕 (annRem p a ψ) ζ‖ + ‖ζ‖ * ‖𝓕 (annRem p a ψ) ζ‖ := by ring
  rw [hsplit]
  have := M_chi1_pos; have := M_chi2_pos
  unfold C_ann
  have h1_b' : ‖𝓕 (annRem p a ψ) ζ‖ ≤ 216 * M_chi1 * (3 : ℝ) ^ p * (M0 + M1) :=
    h1_b.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  linarith

private def chiHalfFourier (lam : ℝ) : ℂ :=
  ∫ r in Set.Ioo (0 : ℝ) 3, (chi r : ℂ) * Complex.exp ((↑(-2 * π * lam * r) : ℂ) * Complex.I)

def C_chi_even : ℝ :=
  (∫ r : ℝ, ‖(chi r : ℂ)‖) + (4 * π ^ 2)⁻¹ * ∫ r : ℝ, ‖iteratedDeriv 2 (fun s : ℝ => (chi s : ℂ)) r‖

lemma C_chi_even_nonneg : 0 ≤ C_chi_even := by
  unfold C_chi_even
  exact add_nonneg (integral_nonneg fun _ => norm_nonneg _)
    (mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _))

private lemma norm_chiHalfFourier_add_neg_le (lam : ℝ) :
    ‖chiHalfFourier lam + chiHalfFourier (-lam)‖ ≤ C_chi_even / (1 + lam ^ 2) := by
  have hsum_eq : chiHalfFourier lam + chiHalfFourier (-lam) =
      𝓕 (fun r : ℝ => (chi r : ℂ)) lam := by
    rw [Real.fourier_eq']
    have hneg_eq : chiHalfFourier (-lam) =
        ∫ r in Set.Ioo (-3 : ℝ) 0, (chi r : ℂ) * Complex.exp ((↑(-2 * π * lam * r) : ℂ) * Complex.I) := by
      unfold chiHalfFourier
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 3),
          ← intervalIntegral.integral_of_le (by norm_num : (-3 : ℝ) ≤ 0)]
      have h1 := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 3)
        (f := fun r : ℝ => (chi r : ℂ) * Complex.exp ((↑(-2 * π * lam * r) : ℂ) * Complex.I))
      simp only [neg_zero] at h1
      rw [← h1]
      refine intervalIntegral.integral_congr fun r _ => ?_
      rw [chi_even]
      congr 2; push_cast; ring
    rw [hneg_eq, chiHalfFourier]
    have hcont : Continuous (fun r : ℝ => (chi r : ℂ) * Complex.exp ((↑(-2 * π * lam * r) : ℂ) * Complex.I)) :=
      (Complex.continuous_ofReal.comp chi_contDiff.continuous).mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const))
    have hjoin :
        (∫ r in Set.Ioo (0 : ℝ) 3, (chi r : ℂ) * Complex.exp ((↑(-2 * π * lam * r) : ℂ) * Complex.I)) +
        (∫ r in Set.Ioo (-3 : ℝ) 0, (chi r : ℂ) * Complex.exp ((↑(-2 * π * lam * r) : ℂ) * Complex.I)) =
        ∫ r in Set.Ioo (-3 : ℝ) 3, (chi r : ℂ) * Complex.exp ((↑(-2 * π * lam * r) : ℂ) * Complex.I) := by
      rw [add_comm, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by norm_num : (-3 : ℝ) ≤ 0),
          ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 3),
          ← intervalIntegral.integral_of_le (by norm_num : (-3 : ℝ) ≤ 3),
          intervalIntegral.integral_add_adjacent_intervals
            (hcont.intervalIntegrable (-3) 0) (hcont.intervalIntegrable 0 3)]
    rw [hjoin, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae ?_
    have hne : ∀ᵐ r : ℝ ∂volume, r ≠ -3 ∧ r ≠ 3 := by
      have h1 : ∀ᵐ r : ℝ ∂volume, r ≠ -3 := by rw [ae_iff]; simp
      have h2 : ∀ᵐ r : ℝ ∂volume, r ≠ 3 := by rw [ae_iff]; simp
      filter_upwards [h1, h2] with r hr1 hr2 using ⟨hr1, hr2⟩
    filter_upwards [hne] with r ⟨hr1, hr2⟩
    by_cases hm : r ∈ Set.Ioo (-3 : ℝ) 3
    · rw [Set.indicator_of_mem hm, smul_eq_mul, mul_comm]
      congr 2; simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring
    · rw [Set.indicator_of_notMem hm]
      have h3 : 3 ≤ |r| := by
        by_contra hlt; push Not at hlt
        have habs := abs_lt.mp hlt
        exact hm ⟨habs.1, habs.2⟩
      simp [chi_eq_zero h3]
  rw [hsum_eq, le_div_iff₀ (by positivity)]
  rw [mul_comm]
  have hf_cd : ContDiff ℝ 2 (fun r : ℝ => (chi r : ℂ)) :=
    (Complex.ofRealCLM.contDiff.comp chi_contDiff).of_le (by simp)
  have hf_int : ∀ k ≤ 2, Integrable (iteratedDeriv k (fun r : ℝ => (chi r : ℂ))) volume := fun k _ => by
    have hcd : ContDiff ℝ ∞ (fun r : ℝ => (chi r : ℂ)) := Complex.ofRealCLM.contDiff.comp chi_contDiff
    have hcs : HasCompactSupport (fun r : ℝ => (chi r : ℂ)) :=
      chi_hasCompactSupport.comp_left Complex.ofReal_zero
    have hcs_k : ∀ m : ℕ, HasCompactSupport (iteratedDeriv m (fun r : ℝ => (chi r : ℂ))) := by
      intro m
      induction m with
      | zero => simpa [iteratedDeriv_zero] using hcs
      | succ m ih => rw [iteratedDeriv_succ]; exact ih.deriv
    exact (hcd.continuous_iteratedDeriv k (by simp)).integrable_of_hasCompactSupport (hcs_k k)
  exact Real.one_add_sq_mul_norm_fourier_le hf_cd hf_int lam

def C_chi_odd : ℝ := (1 + 3 * M_chi1) / π

lemma C_chi_odd_pos : 0 < C_chi_odd := by
  have := M_chi1_pos; unfold C_chi_odd; positivity

private lemma abs_mul_norm_chiHalfFourier_sub_neg_le (lam : ℝ) :
    |lam| * ‖chiHalfFourier lam - chiHalfFourier (-lam)‖ ≤ C_chi_odd := by
  have hsub : chiHalfFourier lam - chiHalfFourier (-lam) =
      (-2 * Complex.I) * ((∫ r in Set.Ioo (0 : ℝ) 3, chi r * Real.sin (2 * π * lam * r) : ℝ) : ℂ) := by
    unfold chiHalfFourier
    have hint : ∀ l : ℝ, IntegrableOn
        (fun r : ℝ => (chi r : ℂ) * Complex.exp ((↑(-2 * π * l * r) : ℂ) * Complex.I))
        (Set.Ioo (0 : ℝ) 3) volume := fun l =>
      (((Complex.continuous_ofReal.comp chi_contDiff.continuous).mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
          continuous_const))).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hint_sin : IntegrableOn (fun r : ℝ => chi r * Real.sin (2 * π * lam * r)) (Set.Ioo (0 : ℝ) 3) volume :=
      ((chi_contDiff.continuous.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hofReal : ((∫ r in Set.Ioo (0 : ℝ) 3, chi r * Real.sin (2 * π * lam * r) : ℝ) : ℂ) =
        ∫ r in Set.Ioo (0 : ℝ) 3, ((chi r * Real.sin (2 * π * lam * r) : ℝ) : ℂ) :=
      (Complex.ofRealCLM.integral_comp_comm hint_sin).symm
    rw [← integral_sub (hint lam) (hint (-lam)), hofReal, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
    change (chi r : ℂ) * Complex.exp (↑(-2 * π * lam * r) * Complex.I) -
        (chi r : ℂ) * Complex.exp (↑(-2 * π * -lam * r) * Complex.I) =
      (-2 * Complex.I) * ((chi r * Real.sin (2 * π * lam * r) : ℝ) : ℂ)
    set α : ℂ := ((2 * π * lam * r : ℝ) : ℂ)
    have h1 : (↑(-2 * π * lam * r) : ℂ) * Complex.I = (-α) * Complex.I := by
      dsimp only [α]; push_cast; ring
    have h2 : (↑(-2 * π * -lam * r) : ℂ) * Complex.I = α * Complex.I := by
      dsimp only [α]; push_cast; ring
    rw [h1, h2, ← mul_sub, Complex.exp_mul_I, Complex.exp_mul_I,
        Complex.cos_neg, Complex.sin_neg, Complex.ofReal_mul, Complex.ofReal_sin]
    ring
  rw [hsub, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]

  have hftc :
      (∫ r in (0 : ℝ)..3, (deriv chi r * Real.cos (2 * π * lam * r) -
        2 * π * lam * (chi r * Real.sin (2 * π * lam * r)))) = -1 := by
    have hd : ∀ r : ℝ, HasDerivAt (fun s : ℝ => chi s * Real.cos (2 * π * lam * s))
        (deriv chi r * Real.cos (2 * π * lam * r) -
          2 * π * lam * (chi r * Real.sin (2 * π * lam * r))) r := fun r => by
      have h1 := (chi_contDiff.differentiable (by simp) r).hasDerivAt
      have h2 : HasDerivAt (fun s : ℝ => Real.cos (2 * π * lam * s))
          (-Real.sin (2 * π * lam * r) * (2 * π * lam)) r := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_cos (2 * π * lam * r)).comp r ((hasDerivAt_id r).const_mul (2 * π * lam))
      have h3 := h1.fun_mul h2
      have heq : deriv chi r * Real.cos (2 * π * lam * r) +
          chi r * (-Real.sin (2 * π * lam * r) * (2 * π * lam)) =
          deriv chi r * Real.cos (2 * π * lam * r) - 2 * π * lam * (chi r * Real.sin (2 * π * lam * r)) := by ring
      rwa [heq] at h3
    have hcont : Continuous (fun r : ℝ => deriv chi r * Real.cos (2 * π * lam * r) -
        2 * π * lam * (chi r * Real.sin (2 * π * lam * r))) :=
      ((chi_contDiff.continuous_deriv (by simp)).mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).sub
        (continuous_const.mul (chi_contDiff.continuous.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))))
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) (hcont.intervalIntegrable 0 3)
    have h3 : chi 3 = 0 := chi_eq_zero (by norm_num)
    have h0 : chi 0 = 1 := chi_eq_one (by norm_num)
    simp only [h3, zero_mul, h0, one_mul, mul_zero, Real.cos_zero, zero_sub] at h
    exact h
  have hcont1 : Continuous (fun r : ℝ => deriv chi r * Real.cos (2 * π * lam * r)) :=
    (chi_contDiff.continuous_deriv (by simp)).mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hcont2 : Continuous (fun r : ℝ => chi r * Real.sin (2 * π * lam * r)) :=
    chi_contDiff.continuous.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  rw [intervalIntegral.integral_sub (hcont1.intervalIntegrable 0 3)
        ((hcont2.intervalIntegrable 0 3).const_mul (2 * π * lam)),
      intervalIntegral.integral_const_mul] at hftc
  have hident : 2 * π * lam * (∫ r in Set.Ioo (0 : ℝ) 3, chi r * Real.sin (2 * π * lam * r)) =
      1 + ∫ r in Set.Ioo (0 : ℝ) 3, deriv chi r * Real.cos (2 * π * lam * r) := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 3),
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 3)]
    linarith
  have hbound : 2 * π * |lam| * |∫ r in Set.Ioo (0 : ℝ) 3, chi r * Real.sin (2 * π * lam * r)| ≤ 1 + 3 * M_chi1 := by
    have hlhs : 2 * π * |lam| * |∫ r in Set.Ioo (0 : ℝ) 3, chi r * Real.sin (2 * π * lam * r)| =
        |2 * π * lam * ∫ r in Set.Ioo (0 : ℝ) 3, chi r * Real.sin (2 * π * lam * r)| := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    rw [hlhs, hident]
    refine (abs_add_le _ _).trans ?_
    rw [abs_one]
    have h2 : |∫ r in Set.Ioo (0 : ℝ) 3, deriv chi r * Real.cos (2 * π * lam * r)| ≤ 3 * M_chi1 := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hint_n : IntegrableOn (fun r : ℝ => ‖deriv chi r * Real.cos (2 * π * lam * r)‖) (Set.Ioo (0 : ℝ) 3) volume :=
        (hcont1.norm.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
      calc
        ∫ r in Set.Ioo (0 : ℝ) 3, ‖deriv chi r * Real.cos (2 * π * lam * r)‖
            ≤ ∫ _r in Set.Ioo (0 : ℝ) 3, M_chi1 :=
              setIntegral_mono_on hint_n (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo fun r _ => by
                rw [Real.norm_eq_abs, abs_mul]
                have := M_chi1_pos
                simpa using mul_le_mul (deriv_chi_abs_le r) (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
        _ = 3 * M_chi1 := by
              rw [setIntegral_const, Measure.real_def, Real.volume_Ioo, sub_zero,
                  ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
    linarith
  unfold C_chi_odd
  rw [le_div_iff₀ Real.pi_pos]
  linarith

private lemma integral_sin_div_one_add_sq_cos_le {R : ℝ} (hR : 0 < R) :
    ∫ θ in Set.Ioo (0 : ℝ) π, Real.sin θ / (1 + (R * Real.cos θ) ^ 2) ≤ π / R := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le Real.pi_pos.le]
  have hd : ∀ θ : ℝ, HasDerivAt (fun s : ℝ => -(Real.arctan (R * Real.cos s) / R))
      (Real.sin θ / (1 + (R * Real.cos θ) ^ 2)) θ := fun θ => by
    have h1 : HasDerivAt (fun s : ℝ => R * Real.cos s) (R * (-Real.sin θ)) θ :=
      (Real.hasDerivAt_cos θ).const_mul R
    have h2 := (Real.hasDerivAt_arctan (R * Real.cos θ)).comp θ h1
    have h3 := (h2.div_const R).fun_neg
    exact h3.congr_deriv (by field_simp [hR.ne'])
  have hcont : Continuous (fun θ : ℝ => Real.sin θ / (1 + (R * Real.cos θ) ^ 2)) :=
    Real.continuous_sin.div (continuous_const.add ((continuous_const.mul Real.continuous_cos).pow 2))
      fun θ => ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ) (hcont.intervalIntegrable 0 π),
      Real.cos_pi, Real.cos_zero, mul_neg_one, mul_one, Real.arctan_neg]
  have hlt := Real.arctan_lt_pi_div_two R
  have hrew : -(-Real.arctan R / R) - -(Real.arctan R / R) = 2 * Real.arctan R / R := by ring
  rw [hrew]
  exact div_le_div_of_nonneg_right (by linarith) hR.le

def C_K0 : ℝ := 24 * π + π ^ 2 * C_chi_even + 3 * π ^ 2 * C_chi_odd

lemma C_K0_pos : 0 < C_K0 := by
  have := C_chi_even_nonneg; have := C_chi_odd_pos; unfold C_K0; positivity

theorem norm_fourier_radKernel_zero_le {ψ : EuclVec → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    {M0 M1 : ℝ} (hM0 : 0 ≤ M0) (hM1 : 0 ≤ M1)
    (h0 : ∀ w : EuclVec, ‖w‖ = 1 → ‖ψ w‖ ≤ M0)
    (h1 : ∀ a : Fin 3, ∀ w : EuclVec, ‖w‖ = 1 → ‖pderivE a ψ w‖ ≤ M1)
    (ζ : EuclVec) :
    (1 + ‖ζ‖) * ‖𝓕 (radKernel 0 ψ) ζ‖ ≤ C_K0 * (M0 + M1) := by
  have hL1 : ‖𝓕 (radKernel 0 ψ) ζ‖ ≤ 12 * π * M0 := by
    simpa using (Real.norm_fourier_le_integral_norm _ ζ).trans
      (integral_norm_radKernel_le 0 hψ.continuous hM0 h0)
  by_cases hζ_small : ‖ζ‖ ≤ 1
  · have hstep : (1 + ‖ζ‖) * ‖𝓕 (radKernel 0 ψ) ζ‖ ≤ 24 * π * M0 := by
      calc
        (1 + ‖ζ‖) * ‖𝓕 (radKernel 0 ψ) ζ‖ ≤ 2 * (12 * π * M0) :=
          mul_le_mul (by linarith) hL1 (norm_nonneg _) (by norm_num)
        _ = 24 * π * M0 := by ring
    refine hstep.trans ?_
    unfold C_K0
    have := C_chi_even_nonneg; have := C_chi_odd_pos
    have hnn1 : 0 ≤ π ^ 2 * C_chi_even := by positivity
    have hnn2 : 0 ≤ 3 * π ^ 2 * C_chi_odd := by positivity
    nlinarith [Real.pi_pos]

  push Not at hζ_small
  set R : ℝ := ‖ζ‖
  have hR_pos : 0 < R := by linarith
  set v : EuclVec := R⁻¹ • ζ
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hR_pos.ne']
  set Q : EuclVec ≃ₗᵢ[ℝ] EuclVec := householderToE2 v hv_norm
  have hQe2 : Q (e3 2) = v := householderToE2_apply_e2 v hv_norm
  have hinner_Q : ∀ z : EuclVec, ⟪Q z, ζ⟫ = R * z 2 := fun z => by
    have hζv : ζ = R • v := by simp [v, smul_smul, mul_inv_cancel₀ hR_pos.ne']
    rw [hζv, inner_smul_right, ← hQe2, Q.inner_map_map, inner_e3_right]

  let ψQ : EuclVec → ℂ := fun w => ψ (Q w)
  have hψQ_cd : ContDiff ℝ ∞ ψQ := hψ.comp Q.toContinuousLinearEquiv.contDiff
  have hF_rot : 𝓕 (radKernel 0 ψ) ζ =
      ∫ z : EuclVec, Complex.exp ((↑(-2 * π * R * z 2) : ℂ) * Complex.I) * radKernel 0 ψQ z := by
    rw [Real.fourier_eq']
    simp_rw [smul_eq_mul]
    rw [← (householderToE2_measurePreserving v hv_norm).integral_comp Q.toHomeomorph.measurableEmbedding]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    have hQz0 : (Q z = 0) ↔ (z = 0) := Q.map_eq_zero_iff
    have hQnorm : ‖Q z‖ = ‖z‖ := Q.norm_map z
    have harg : -2 * π * ⟪Q z, ζ⟫ = -2 * π * R * z 2 := by rw [hinner_Q]; ring
    rw [harg]
    congr 1
    change radKernel 0 ψ (Q z) = radKernel 0 ψQ z
    unfold radKernel
    by_cases hz0 : z = 0
    · simp [hz0]
    · have hQz_ne : Q z ≠ 0 := mt hQz0.mp hz0
      simp only [hQz_ne, hz0, ↓reduceIte]
      rw [hQnorm]
      simp [ψQ, map_smul]

  let hAng (θ : ℝ) : ℂ := ∫ φ in Set.Ioo (0 : ℝ) (2 * π), ψQ (toE3 (sphDir θ φ))
  have hhAng_cont : Continuous hAng := by
    have heq : hAng = fun θ => ∫ φ in Set.Icc (0 : ℝ) (2 * π), ψQ (toE3 (sphDir θ φ)) :=
      funext fun θ => MeasureTheory.integral_Icc_eq_integral_Ioo.symm
    rw [heq]
    refine continuous_parametric_integral_of_continuous
      (f := fun θ φ => ψQ (toE3 (sphDir θ φ))) ?_ isCompact_Icc
    exact hψQ_cd.continuous.comp (toE3.continuous.comp sphDir_contDiff.continuous)
  have hF_sph : 𝓕 (radKernel 0 ψ) ζ =
      ∫ θ in Set.Ioo (0 : ℝ) π, ((Real.sin θ : ℝ) : ℂ) * (chiHalfFourier (R * Real.cos θ) * hAng θ) := by
    rw [hF_rot]
    have hint_rot : Integrable (fun z : EuclVec =>
        Complex.exp ((↑(-2 * π * R * z 2) : ℂ) * Complex.I) * radKernel 0 ψQ z) volume := by
      have h1 := (radKernel_integrable 0 hψQ_cd.continuous).norm
      have hmeas : AEStronglyMeasurable
          (fun z : EuclVec => Complex.exp ((↑(-2 * π * R * z 2) : ℂ) * Complex.I) * radKernel 0 ψQ z) volume :=
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul (contDiff_euclCoord_real 2).continuous)).mul continuous_const)).aestronglyMeasurable.mul
          (radKernel_integrable 0 hψQ_cd.continuous).aestronglyMeasurable
      exact h1.mono' hmeas (Eventually.of_forall fun z => by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
    rw [← toE3_measurePreserving.integral_comp toE3.toHomeomorph.measurableEmbedding]
    have hint_v : Integrable (fun x : Vec 3 =>
        Complex.exp ((↑(-2 * π * R * (toE3 x) 2) : ℂ) * Complex.I) * radKernel 0 ψQ (toE3 x)) volume :=
      toE3_measurePreserving.integrable_comp_of_integrable hint_rot
    have hsupp : ∀ x : Vec 3, x ∉ closedBallE 3 →
        Complex.exp ((↑(-2 * π * R * (toE3 x) 2) : ℂ) * Complex.I) * radKernel 0 ψQ (toE3 x) = 0 := fun x hx => by
      have hgt : 3 < ‖toE3 x‖ := by rw [norm_toE3]; exact lt_of_not_ge hx
      rw [radKernel_eq_zero_of_gt_three 0 ψQ hgt, mul_zero]
    rw [integral_eq_spherical_ball (R := 3) (by norm_num) hint_v hsupp]

    let G3 (r θ φ : ℝ) : ℂ :=
      ((Real.sin θ : ℝ) : ℂ) * ((chi r : ℂ) * Complex.exp ((↑(-2 * π * (R * Real.cos θ) * r) : ℂ) * Complex.I)) *
        ψQ (toE3 (sphDir θ φ))
    have hG3_eq : ∀ r ∈ Set.Ioo (0 : ℝ) 3, ∀ θ φ : ℝ,
        (r ^ 2 * Real.sin θ) • (Complex.exp ((↑(-2 * π * R * (toE3 (r • sphDir θ φ)) 2) : ℂ) * Complex.I) *
          radKernel 0 ψQ (toE3 (r • sphDir θ φ))) = G3 r θ φ := fun r hr θ φ => by
      have hr_pos : 0 < r := hr.1
      have hnorm : ‖toE3 (r • sphDir θ φ)‖ = r := by
        rw [norm_toE3]; simpa [sphMap3] using euclNorm_sphMap3 (p := ![r, θ, φ]) hr_pos.le
      have hne : toE3 (r • sphDir θ φ) ≠ 0 := fun h => by rw [h, norm_zero] at hnorm; linarith
      have hdir : r⁻¹ • toE3 (r • sphDir θ φ) = toE3 (sphDir θ φ) := by
        ext k; simp [toE3_apply, hr_pos.ne']
      have hz2 : (toE3 (r • sphDir θ φ)) 2 = r * Real.cos θ := by
        simp [toE3_apply, sphDir]
      unfold radKernel G3
      simp only [hne, ↓reduceIte]
      rw [hnorm, hdir, hz2, Complex.real_smul]
      have hcancel : ((r ^ 2 * Real.sin θ : ℝ) : ℂ) * ((chi r * r ^ ((0 : ℤ) - 2) : ℝ) : ℂ) =
          ((Real.sin θ : ℝ) : ℂ) * (chi r : ℂ) := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1
        have : r ^ ((0 : ℤ) - 2) = (r ^ 2)⁻¹ := by simp
        rw [this]; field_simp [hr_pos.ne']
      have hexp : (↑(-2 * π * R * (r * Real.cos θ)) : ℂ) * Complex.I =
          (↑(-2 * π * (R * Real.cos θ) * r) : ℂ) * Complex.I := by push_cast; ring
      rw [hexp]
      calc
        ((r ^ 2 * Real.sin θ : ℝ) : ℂ) * (Complex.exp (↑(-2 * π * (R * Real.cos θ) * r) * Complex.I) *
            (((chi r * r ^ ((0 : ℤ) - 2) : ℝ) : ℂ) * ψQ (toE3 (sphDir θ φ))))
            = (((r ^ 2 * Real.sin θ : ℝ) : ℂ) * ((chi r * r ^ ((0 : ℤ) - 2) : ℝ) : ℂ)) *
                Complex.exp (↑(-2 * π * (R * Real.cos θ) * r) * Complex.I) * ψQ (toE3 (sphDir θ φ)) := by ring
        _ = _ := by rw [hcancel]; ring
    have hstep1 :
        (∫ r in Set.Ioo (0 : ℝ) 3, ∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in Set.Ioo (0 : ℝ) (2 * π),
          (r ^ 2 * Real.sin θ) • (Complex.exp ((↑(-2 * π * R * (toE3 (r • sphDir θ φ)) 2) : ℂ) * Complex.I) *
            radKernel 0 ψQ (toE3 (r • sphDir θ φ)))) =
        ∫ r in Set.Ioo (0 : ℝ) 3, ∫ θ in Set.Ioo (0 : ℝ) π,
          ((Real.sin θ : ℝ) : ℂ) * ((chi r : ℂ) * Complex.exp ((↑(-2 * π * (R * Real.cos θ) * r) : ℂ) * Complex.I)) *
            hAng θ := by
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr =>
        setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
      rw [setIntegral_congr_fun measurableSet_Ioo fun φ _ => hG3_eq r hr θ φ]
      exact integral_const_mul _ _
    rw [hstep1]
    have hcont_rθ : Continuous (Function.uncurry fun r θ : ℝ =>
        ((Real.sin θ : ℝ) : ℂ) * ((chi r : ℂ) * Complex.exp ((↑(-2 * π * (R * Real.cos θ) * r) : ℂ) * Complex.I)) *
          hAng θ) := by
      change Continuous (fun q : ℝ × ℝ =>
        ((Real.sin q.2 : ℝ) : ℂ) * ((chi q.1 : ℂ) * Complex.exp ((↑(-2 * π * (R * Real.cos q.2) * q.1) : ℂ) * Complex.I)) *
          hAng q.2)
      exact ((Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_snd)).mul
        ((Complex.continuous_ofReal.comp (chi_contDiff.continuous.comp continuous_fst)).mul
          (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
            ((continuous_const.mul (continuous_const.mul (Real.continuous_cos.comp continuous_snd))).mul
              continuous_fst)).mul continuous_const)))).mul (hhAng_cont.comp continuous_snd)
    have hint_rθ : Integrable (Function.uncurry fun r θ : ℝ =>
        ((Real.sin θ : ℝ) : ℂ) * ((chi r : ℂ) * Complex.exp ((↑(-2 * π * (R * Real.cos θ) * r) : ℂ) * Complex.I)) *
          hAng θ) ((volume.restrict (Set.Ioo (0 : ℝ) 3)).prod (volume.restrict (Set.Ioo (0 : ℝ) π))) := by
      rw [Measure.prod_restrict]
      exact (hcont_rθ.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    rw [MeasureTheory.integral_integral_swap hint_rθ]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
    have hpull : (fun r : ℝ =>
        ((Real.sin θ : ℝ) : ℂ) * ((chi r : ℂ) * Complex.exp ((↑(-2 * π * (R * Real.cos θ) * r) : ℂ) * Complex.I)) *
          hAng θ) =
        fun r => (((Real.sin θ : ℝ) : ℂ) * hAng θ) *
          ((chi r : ℂ) * Complex.exp ((↑(-2 * π * (R * Real.cos θ) * r) : ℂ) * Complex.I)) :=
      funext fun r => by ring
    rw [hpull, integral_const_mul]
    unfold chiHalfFourier; ring

  have hhAng_bound : ∀ θ : ℝ, ‖hAng θ‖ ≤ 2 * π * M0 := fun θ => by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hint : IntegrableOn (fun φ => ‖ψQ (toE3 (sphDir θ φ))‖) (Set.Ioo (0 : ℝ) (2 * π)) volume :=
      (((hψQ_cd.continuous.comp (toE3.continuous.comp (sphDir_contDiff.continuous.comp
        (continuous_const.prodMk continuous_id)))).norm).continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Ioo_subset_Icc_self
    calc
      ∫ φ in Set.Ioo (0 : ℝ) (2 * π), ‖ψQ (toE3 (sphDir θ φ))‖
          ≤ ∫ _φ in Set.Ioo (0 : ℝ) (2 * π), M0 :=
            setIntegral_mono_on hint (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo fun φ _ => by
              apply h0
              rw [Q.norm_map, norm_toE3, euclNorm_sphDir]
      _ = 2 * π * M0 := by
            rw [setIntegral_const, Measure.real_def, Real.volume_Ioo, sub_zero,
                ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  have hhAng_lip : ∀ θ₁ θ₂ : ℝ, ‖hAng θ₁ - hAng θ₂‖ ≤ 6 * π * M1 * |θ₁ - θ₂| := fun θ₁ θ₂ => by
    have hint : ∀ θ : ℝ, IntegrableOn (fun φ => ψQ (toE3 (sphDir θ φ))) (Set.Ioo (0 : ℝ) (2 * π)) volume := fun θ =>
      ((hψQ_cd.continuous.comp (toE3.continuous.comp (sphDir_contDiff.continuous.comp
        (continuous_const.prodMk continuous_id)))).continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Ioo_subset_Icc_self
    rw [← integral_sub (hint θ₁) (hint θ₂)]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hpt_lip : ∀ φ : ℝ, ‖ψQ (toE3 (sphDir θ₁ φ)) - ψQ (toE3 (sphDir θ₂ φ))‖ ≤ 3 * M1 * |θ₁ - θ₂| := fun φ => by
      let γ : ℝ → EuclVec := fun θ => Q (toE3 (sphDir θ φ))
      let γ' : ℝ → EuclVec := fun θ => Q (toE3 ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ])
      have hγ_d : ∀ θ : ℝ, HasDerivAt γ (γ' θ) θ := fun θ => by
        have hdecomp : (fun s : ℝ => toE3 (sphDir s φ)) =
            fun s => ((Real.sin s * Real.cos φ) • e3 0 + (Real.sin s * Real.sin φ) • e3 1) + Real.cos s • e3 2 := by
          funext s; ext k; fin_cases k <;> simp [toE3_apply, sphDir, e3_apply]
        have hdecomp' : toE3 ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ] =
            ((Real.cos θ * Real.cos φ) • e3 0 + (Real.cos θ * Real.sin φ) • e3 1) + (-Real.sin θ) • e3 2 := by
          ext k; fin_cases k <;> simp [toE3_apply, e3_apply]
        have h1 : HasDerivAt (fun s : ℝ => toE3 (sphDir s φ))
            (toE3 ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ]) θ := by
          rw [hdecomp, hdecomp']
          exact ((((Real.hasDerivAt_sin θ).mul_const (Real.cos φ)).smul_const (e3 0)).add
            (((Real.hasDerivAt_sin θ).mul_const (Real.sin φ)).smul_const (e3 1))).add
            ((Real.hasDerivAt_cos θ).smul_const (e3 2))
        simpa [Function.comp_def, γ, γ'] using Q.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt θ h1
      have hcomp_d : ∀ θ : ℝ, HasDerivAt (fun s => ψ (γ s)) (fderiv ℝ ψ (γ θ) (γ' θ)) θ := fun θ =>
        (hψ.differentiable (by simp) (γ θ)).hasFDerivAt.comp_hasDerivAt θ (hγ_d θ)
      have hderiv_le : ∀ θ : ℝ, ‖deriv (fun s => ψ (γ s)) θ‖ ≤ 3 * M1 := fun θ => by
        rw [(hcomp_d θ).deriv, fderiv_eq_sum_pderivE (γ θ) (γ' θ)]
        have hγ_norm : ‖γ θ‖ = 1 := by rw [Q.norm_map, norm_toE3, euclNorm_sphDir]
        have hγ'_norm : ‖γ' θ‖ = 1 := by
          rw [Q.norm_map, norm_toE3, euclNorm]
          have hsq : euclNormSq ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ] = 1 := by
            unfold euclNormSq; rw [Fin.sum_univ_three]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.head_cons, Matrix.tail_cons]
            have h1 := Real.sin_sq_add_cos_sq φ
            have h2 := Real.sin_sq_add_cos_sq θ
            nlinarith
          rw [hsq, Real.sqrt_one]
        refine (norm_sum_le _ _).trans ?_
        calc
          ∑ a : Fin 3, ‖((γ' θ a : ℝ) : ℂ) * pderivE a ψ (γ θ)‖
              ≤ ∑ _a : Fin 3, M1 := Finset.sum_le_sum fun a _ => by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                have ha : |γ' θ a| ≤ 1 := by simpa [hγ'_norm] using norm_apply_le_norm_euclVec (γ' θ) a
                simpa using mul_le_mul ha (h1 a (γ θ) hγ_norm) (norm_nonneg _) zero_le_one
          _ = 3 * M1 := by simp
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ)
        (f := fun s => ψ (γ s)) (C := 3 * M1)
        (fun θ _ => (hcomp_d θ).differentiableAt)
        (fun θ _ => hderiv_le θ) convex_univ (mem_univ θ₂) (mem_univ θ₁)
      simpa [ψQ, γ, Real.norm_eq_abs] using hmvt
    have hint_diff : IntegrableOn (fun φ => ‖ψQ (toE3 (sphDir θ₁ φ)) - ψQ (toE3 (sphDir θ₂ φ))‖)
        (Set.Ioo (0 : ℝ) (2 * π)) volume := ((hint θ₁).sub (hint θ₂)).norm
    calc
      ∫ φ in Set.Ioo (0 : ℝ) (2 * π), ‖ψQ (toE3 (sphDir θ₁ φ)) - ψQ (toE3 (sphDir θ₂ φ))‖
          ≤ ∫ _φ in Set.Ioo (0 : ℝ) (2 * π), 3 * M1 * |θ₁ - θ₂| :=
            setIntegral_mono_on hint_diff (integrableOn_const (hs := measure_Ioo_lt_top.ne))
              measurableSet_Ioo fun φ _ => hpt_lip φ
      _ = 6 * π * M1 * |θ₁ - θ₂| := by
            rw [setIntegral_const, Measure.real_def, Real.volume_Ioo, sub_zero,
                ENNReal.toReal_ofReal (by positivity), smul_eq_mul]; ring
  have hhAng_anti : ∀ θ ∈ Set.Ioo (0 : ℝ) π, ‖hAng θ - hAng (π - θ)‖ ≤ 6 * π ^ 2 * M1 * |Real.cos θ| := fun θ hθ => by
    have h1 := hhAng_lip θ (π - θ)
    have hu_nn : 0 ≤ |π / 2 - θ| := abs_nonneg _
    have hu_le : |π / 2 - θ| ≤ π / 2 := abs_le.mpr ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    have hsin_ge := Real.mul_le_sin hu_nn hu_le
    have hsin_eq : Real.sin |π / 2 - θ| = |Real.cos θ| := by
      by_cases hle : θ ≤ π / 2
      · rw [abs_of_nonneg (by linarith), Real.sin_pi_div_two_sub,
            abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hle⟩)]
      · push Not at hle
        rw [abs_of_neg (by linarith), neg_sub,
            show θ - π / 2 = -(π / 2 - θ) by ring, Real.sin_neg, Real.sin_pi_div_two_sub,
            abs_of_neg (Real.cos_neg_of_pi_div_two_lt_of_lt hle (by linarith [hθ.2]))]
    rw [hsin_eq] at hsin_ge
    have habs_eq : |θ - (π - θ)| = 2 * |π / 2 - θ| := by
      rw [show θ - (π - θ) = -2 * (π / 2 - θ) by ring, abs_mul]; norm_num
    have hle_cos : |θ - (π - θ)| ≤ π * |Real.cos θ| := by
      rw [habs_eq]
      have hdiv : 2 / π * |π / 2 - θ| = (2 * |π / 2 - θ|) / π := by ring
      rw [hdiv, div_le_iff₀ Real.pi_pos] at hsin_ge
      linarith
    calc
      ‖hAng θ - hAng (π - θ)‖ ≤ 6 * π * M1 * |θ - (π - θ)| := h1
      _ ≤ 6 * π * M1 * (π * |Real.cos θ|) := mul_le_mul_of_nonneg_left hle_cos (by positivity)
      _ = 6 * π ^ 2 * M1 * |Real.cos θ| := by ring

  let Fθ (θ : ℝ) : ℂ := ((Real.sin θ : ℝ) : ℂ) * (chiHalfFourier (R * Real.cos θ) * hAng θ)
  have hFθ_cont : Continuous Fθ := by
    have hI_c : Continuous chiHalfFourier := by
      have heq : chiHalfFourier = fun lam =>
          ∫ r in Set.Icc (0 : ℝ) 3, (chi r : ℂ) * Complex.exp ((↑(-2 * π * lam * r) : ℂ) * Complex.I) :=
        funext fun lam => MeasureTheory.integral_Icc_eq_integral_Ioo.symm
      rw [heq]
      refine continuous_parametric_integral_of_continuous
        (f := fun lam r => (chi r : ℂ) * Complex.exp ((↑(-2 * π * lam * r) : ℂ) * Complex.I)) ?_ isCompact_Icc
      change Continuous (fun q : ℝ × ℝ => (chi q.2 : ℂ) * Complex.exp ((↑(-2 * π * q.1 * q.2) : ℂ) * Complex.I))
      exact (Complex.continuous_ofReal.comp (chi_contDiff.continuous.comp continuous_snd)).mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          ((continuous_const.mul continuous_fst).mul continuous_snd)).mul continuous_const))
    exact (Complex.continuous_ofReal.comp Real.continuous_sin).mul
      ((hI_c.comp (continuous_const.mul Real.continuous_cos)).mul hhAng_cont)
  have hsymm : 𝓕 (radKernel 0 ψ) ζ = (1 / 2 : ℂ) * ∫ θ in Set.Ioo (0 : ℝ) π, (Fθ θ + Fθ (π - θ)) := by
    rw [hF_sph]
    have hflip : ∫ θ in Set.Ioo (0 : ℝ) π, Fθ (π - θ) = ∫ θ in Set.Ioo (0 : ℝ) π, Fθ θ := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le Real.pi_pos.le,
          ← intervalIntegral.integral_of_le Real.pi_pos.le]
      simp [intervalIntegral.integral_comp_sub_left Fθ π (a := (0 : ℝ)) (b := π)]
    have hint1 : IntegrableOn Fθ (Set.Ioo (0 : ℝ) π) volume :=
      (hFθ_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hint2 : IntegrableOn (fun θ => Fθ (π - θ)) (Set.Ioo (0 : ℝ) π) volume :=
      ((hFθ_cont.comp (continuous_const.sub continuous_id)).continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Ioo_subset_Icc_self
    rw [integral_add hint1 hint2, hflip]
    ring
  have hR_bound : R * ‖𝓕 (radKernel 0 ψ) ζ‖ ≤ (π ^ 2 * C_chi_even) * M0 + (3 * π ^ 2 * C_chi_odd) * M1 := by
    rw [hsymm, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have hint_sym : IntegrableOn (fun θ => ‖Fθ θ + Fθ (π - θ)‖) (Set.Ioo (0 : ℝ) π) volume :=
      (((hFθ_cont.add (hFθ_cont.comp (continuous_const.sub continuous_id))).norm).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hpt_sym : ∀ θ ∈ Set.Ioo (0 : ℝ) π,
        ‖Fθ θ + Fθ (π - θ)‖ ≤
          2 * π * C_chi_even * M0 * (Real.sin θ / (1 + (R * Real.cos θ) ^ 2)) +
          (3 * π ^ 2 * C_chi_odd * M1 / R) * Real.sin θ := fun θ hθ => by
      have hsin_nn : 0 ≤ Real.sin θ := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le
      have halg : Fθ θ + Fθ (π - θ) =
          (1 / 2 : ℂ) * ((Real.sin θ : ℝ) : ℂ) *
            ((chiHalfFourier (R * Real.cos θ) + chiHalfFourier (-(R * Real.cos θ))) * (hAng θ + hAng (π - θ))) +
          (1 / 2 : ℂ) * ((Real.sin θ : ℝ) : ℂ) *
            ((chiHalfFourier (R * Real.cos θ) - chiHalfFourier (-(R * Real.cos θ))) * (hAng θ - hAng (π - θ))) := by
        dsimp only [Fθ]
        rw [Real.sin_pi_sub, Real.cos_pi_sub, mul_neg]
        ring
      rw [halg]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_mul, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsin_nn]
        have hI := norm_chiHalfFourier_add_neg_le (R * Real.cos θ)
        have hh : ‖hAng θ + hAng (π - θ)‖ ≤ 4 * π * M0 :=
          (norm_add_le _ _).trans (by linarith [hhAng_bound θ, hhAng_bound (π - θ)])
        have hprod : ‖chiHalfFourier (R * Real.cos θ) + chiHalfFourier (-(R * Real.cos θ))‖ *
            ‖hAng θ + hAng (π - θ)‖ ≤ (C_chi_even / (1 + (R * Real.cos θ) ^ 2)) * (4 * π * M0) :=
          mul_le_mul hI hh (norm_nonneg _) (div_nonneg C_chi_even_nonneg (by positivity))
        calc
          1 / 2 * Real.sin θ * (‖chiHalfFourier (R * Real.cos θ) + chiHalfFourier (-(R * Real.cos θ))‖ *
              ‖hAng θ + hAng (π - θ)‖)
              ≤ 1 / 2 * Real.sin θ * ((C_chi_even / (1 + (R * Real.cos θ) ^ 2)) * (4 * π * M0)) :=
                mul_le_mul_of_nonneg_left hprod (by positivity)
          _ = 2 * π * C_chi_even * M0 * (Real.sin θ / (1 + (R * Real.cos θ) ^ 2)) := by ring
      · rw [norm_mul, norm_mul, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsin_nn]
        have hI := abs_mul_norm_chiHalfFourier_sub_neg_le (R * Real.cos θ)
        have hh := hhAng_anti θ hθ
        have hprod : ‖chiHalfFourier (R * Real.cos θ) - chiHalfFourier (-(R * Real.cos θ))‖ *
            ‖hAng θ - hAng (π - θ)‖ ≤ 6 * π ^ 2 * C_chi_odd * M1 / R := by
          calc
            ‖chiHalfFourier (R * Real.cos θ) - chiHalfFourier (-(R * Real.cos θ))‖ * ‖hAng θ - hAng (π - θ)‖
                ≤ ‖chiHalfFourier (R * Real.cos θ) - chiHalfFourier (-(R * Real.cos θ))‖ *
                    (6 * π ^ 2 * M1 * |Real.cos θ|) :=
                  mul_le_mul_of_nonneg_left hh (norm_nonneg _)
            _ = (6 * π ^ 2 * M1 / R) * (|R * Real.cos θ| *
                  ‖chiHalfFourier (R * Real.cos θ) - chiHalfFourier (-(R * Real.cos θ))‖) := by
                  rw [abs_mul, abs_of_pos hR_pos]; field_simp [hR_pos.ne']
            _ ≤ (6 * π ^ 2 * M1 / R) * C_chi_odd :=
                  mul_le_mul_of_nonneg_left hI (by positivity)
            _ = 6 * π ^ 2 * C_chi_odd * M1 / R := by ring
        calc
          1 / 2 * Real.sin θ * (‖chiHalfFourier (R * Real.cos θ) - chiHalfFourier (-(R * Real.cos θ))‖ *
              ‖hAng θ - hAng (π - θ)‖)
              ≤ 1 / 2 * Real.sin θ * (6 * π ^ 2 * C_chi_odd * M1 / R) :=
                mul_le_mul_of_nonneg_left hprod (by positivity)
          _ = (3 * π ^ 2 * C_chi_odd * M1 / R) * Real.sin θ := by ring
    have hint_t1 : IntegrableOn (fun θ => 2 * π * C_chi_even * M0 * (Real.sin θ / (1 + (R * Real.cos θ) ^ 2)))
        (Set.Ioo (0 : ℝ) π) volume :=
      ((continuous_const.mul (Real.continuous_sin.div
        (continuous_const.add ((continuous_const.mul Real.continuous_cos).pow 2))
        fun _ => ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)))).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hint_t2 : IntegrableOn (fun θ => (3 * π ^ 2 * C_chi_odd * M1 / R) * Real.sin θ)
        (Set.Ioo (0 : ℝ) π) volume :=
      ((continuous_const.mul Real.continuous_sin).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hint_bound : ∫ θ in Set.Ioo (0 : ℝ) π, ‖Fθ θ + Fθ (π - θ)‖ ≤
        2 * π * C_chi_even * M0 * (π / R) + (3 * π ^ 2 * C_chi_odd * M1 / R) * 2 := by
      have hadd : IntegrableOn (fun θ =>
          2 * π * C_chi_even * M0 * (Real.sin θ / (1 + (R * Real.cos θ) ^ 2)) +
          (3 * π ^ 2 * C_chi_odd * M1 / R) * Real.sin θ) (Set.Ioo (0 : ℝ) π) volume :=
        hint_t1.add hint_t2
      have h1 := setIntegral_mono_on hint_sym hadd measurableSet_Ioo hpt_sym
      rw [integral_add hint_t1 hint_t2, integral_const_mul, integral_const_mul] at h1
      have hsin_int : ∫ θ in Set.Ioo (0 : ℝ) π, Real.sin θ = 2 := by
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le,
            integral_sin, Real.cos_zero, Real.cos_pi]; ring
      rw [hsin_int] at h1
      refine h1.trans (add_le_add ?_ le_rfl)
      exact mul_le_mul_of_nonneg_left (integral_sin_div_one_add_sq_cos_le hR_pos)
        (mul_nonneg (mul_nonneg (by positivity) C_chi_even_nonneg) hM0)
    have hnorm_int := (norm_integral_le_integral_norm _).trans hint_bound
    have hmul : R * (1 / 2 * ‖∫ θ in Set.Ioo (0 : ℝ) π, (Fθ θ + Fθ (π - θ))‖) ≤
        R * (1 / 2 * (2 * π * C_chi_even * M0 * (π / R) + (3 * π ^ 2 * C_chi_odd * M1 / R) * 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_int (by norm_num)) hR_pos.le
    refine hmul.trans_eq ?_
    field_simp [hR_pos.ne']

  have h1_mul : (1 + R) * ‖𝓕 (radKernel 0 ψ) ζ‖ = ‖𝓕 (radKernel 0 ψ) ζ‖ + R * ‖𝓕 (radKernel 0 ψ) ζ‖ := by ring
  rw [h1_mul]
  unfold C_K0
  have := C_chi_even_nonneg; have := C_chi_odd_pos
  have hnn1 : 0 ≤ π ^ 2 * C_chi_even := by positivity
  have hnn2 : 0 ≤ 3 * π ^ 2 * C_chi_odd := by positivity
  nlinarith [Real.pi_pos]

def C_K_ord1 : ℝ :=
  C_K0 + 12 * π * 27 + 3 * (216 * M_chi1 * 27 + 12 * π * 27 * 4) / (2 * π)

lemma C_K_ord1_pos : 0 < C_K_ord1 := by
  have := C_K0_pos; have := M_chi1_pos; unfold C_K_ord1; positivity

theorem norm_fourier_radKernel_ord1_le {p : ℕ} (hp : p ≤ 3)
    {ψ : EuclVec → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    {M0 M1 : ℝ} (hM0 : 0 ≤ M0) (hM1 : 0 ≤ M1)
    (h0 : ∀ w : EuclVec, ‖w‖ = 1 → ‖ψ w‖ ≤ M0)
    (h1 : ∀ a : Fin 3, ∀ w : EuclVec, ‖w‖ = 1 → ‖pderivE a ψ w‖ ≤ M1)
    (ζ : EuclVec) :
    (1 + ‖ζ‖) * ‖𝓕 (radKernel p ψ) ζ‖ ≤ C_K_ord1 * (M0 + M1) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp_pos
  · refine (norm_fourier_radKernel_zero_le hψ hM0 hM1 h0 h1 ζ).trans ?_
    have := M_chi1_pos
    exact mul_le_mul_of_nonneg_right (by unfold C_K_ord1; linarith [show (0 : ℝ) ≤ 12 * π * 27 + 3 * (216 * M_chi1 * 27 + 12 * π * 27 * 4) / (2 * π) by positivity]) (by linarith)
  · have h3p : (3 : ℝ) ^ p ≤ 27 := by
      have : (3 : ℝ) ^ p ≤ (3 : ℝ) ^ 3 := pow_le_pow_right₀ (by norm_num) hp
      norm_num at this; exact this
    have h3pm1 : (3 : ℝ) ^ (p - 1) ≤ 27 := by
      have : (3 : ℝ) ^ (p - 1) ≤ (3 : ℝ) ^ 3 := pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at this; exact this
    have hL1 : ‖𝓕 (radKernel p ψ) ζ‖ ≤ 12 * π * 27 * M0 :=
      (Real.norm_fourier_le_integral_norm _ ζ).trans
        ((integral_norm_radKernel_le p hψ.continuous hM0 h0).trans (by gcongr))
    have hcoord : ∀ a : Fin 3,
        2 * π * |ζ a| * ‖𝓕 (radKernel p ψ) ζ‖ ≤
          (216 * M_chi1 * 27 + 12 * π * 27 * 4) * (M0 + M1) := fun a => by
      have hint_sum : Integrable (fun z => annRem p a ψ z + radKernel (p - 1) (angDeriv p a ψ) z) volume :=
        (annRem_integrable p a hψ.continuous).add
          (radKernel_integrable (p - 1) (angDeriv_contDiff hψ p a).continuous)
      have hibp := fourier_pderiv_of_punctured
        (fun z hz => radKernel_eq_zero_of_gt_three p ψ hz)
        (radKernel_integrable p hψ.continuous) hint_sum
        (fun z hz => hasDerivAt_radKernel_pos hp_pos hψ a hz) ζ
      have hnorm_eq : 2 * π * |ζ a| * ‖𝓕 (radKernel p ψ) ζ‖ =
          ‖𝓕 (fun z => annRem p a ψ z + radKernel (p - 1) (angDeriv p a ψ) z) ζ‖ := by
        rw [← hibp, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
            abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      rw [hnorm_eq]
      refine (Real.norm_fourier_le_integral_norm _ ζ).trans ?_
      have hadd_le : ∫ z : EuclVec, ‖annRem p a ψ z + radKernel (p - 1) (angDeriv p a ψ) z‖ ≤
          (∫ z, ‖annRem p a ψ z‖) + (∫ z, ‖radKernel (p - 1) (angDeriv p a ψ) z‖) := by
        have hint1 := (annRem_integrable p a hψ.continuous).norm
        have hint2 := (radKernel_integrable (p - 1) (angDeriv_contDiff hψ p a).continuous).norm
        have hint12 : Integrable (fun z => ‖annRem p a ψ z‖ + ‖radKernel (p - 1) (angDeriv p a ψ) z‖) volume :=
          hint1.add hint2
        rw [← integral_add hint1 hint2]
        exact integral_mono hint_sum.norm hint12 fun z => norm_add_le _ _
      have hb1 : ∫ z, ‖annRem p a ψ z‖ ≤ 216 * M_chi1 * 27 * M0 :=
        (integral_norm_annRem_le p a hψ.continuous hM0 h0).trans (by have := M_chi1_pos; gcongr)
      have hb2 : ∫ z, ‖radKernel (p - 1) (angDeriv p a ψ) z‖ ≤ 12 * π * 27 * (2 * M0 + 4 * M1) :=
        (integral_norm_radKernel_le (p - 1) (angDeriv_contDiff hψ p a).continuous (by positivity)
          (fun w hw => norm_angDeriv_le hM0 hM1 h0 h1 hp a hw)).trans (by gcongr)
      have := M_chi1_pos
      nlinarith [Real.pi_pos]
    have hsum : ‖ζ‖ * ‖𝓕 (radKernel p ψ) ζ‖ ≤
        (3 * (216 * M_chi1 * 27 + 12 * π * 27 * 4) / (2 * π)) * (M0 + M1) := by
      have h2pi : (0 : ℝ) < 2 * π := by positivity
      have hstep : 2 * π * (‖ζ‖ * ‖𝓕 (radKernel p ψ) ζ‖) ≤
          2 * π * ((3 * (216 * M_chi1 * 27 + 12 * π * 27 * 4) / (2 * π)) * (M0 + M1)) := by
        calc
          2 * π * (‖ζ‖ * ‖𝓕 (radKernel p ψ) ζ‖)
              ≤ 2 * π * ((∑ a : Fin 3, |ζ a|) * ‖𝓕 (radKernel p ψ) ζ‖) := by
                gcongr; exact norm_le_sum_abs_euclVec ζ
          _ = ∑ a : Fin 3, 2 * π * |ζ a| * ‖𝓕 (radKernel p ψ) ζ‖ := by
                rw [Finset.sum_mul, Finset.mul_sum]
                exact Finset.sum_congr rfl fun a _ => by ring
          _ ≤ ∑ _a : Fin 3, (216 * M_chi1 * 27 + 12 * π * 27 * 4) * (M0 + M1) :=
                Finset.sum_le_sum fun a _ => hcoord a
          _ = 3 * ((216 * M_chi1 * 27 + 12 * π * 27 * 4) * (M0 + M1)) := by simp
          _ = 2 * π * ((3 * (216 * M_chi1 * 27 + 12 * π * 27 * 4) / (2 * π)) * (M0 + M1)) := by
                field_simp [h2pi.ne']
      exact le_of_mul_le_mul_left hstep h2pi
    have hsplit : (1 + ‖ζ‖) * ‖𝓕 (radKernel p ψ) ζ‖ = ‖𝓕 (radKernel p ψ) ζ‖ + ‖ζ‖ * ‖𝓕 (radKernel p ψ) ζ‖ := by ring
    rw [hsplit]
    have := C_K0_pos; have := M_chi1_pos
    unfold C_K_ord1
    nlinarith [Real.pi_pos]

def C_Kp : ℝ :=
  C_K_ord1 +
    3 * (3 * C_ann + 12 * C_K0) / (2 * π) +
    2 * (12 * π * 27 +
      3 * (216 * (M_chi2 + 3 * M_chi1) * 27 * 4 + 216 * M_chi1 * 27 * 4 + 12 * π * 27 * 40) / (4 * π ^ 2))

lemma C_Kp_pos : 0 < C_Kp := by
  have := C_K_ord1_pos; have := C_ann_pos; have := C_K0_pos; have := M_chi1_pos; have := M_chi2_pos
  unfold C_Kp; positivity

theorem norm_fourier_radKernel_pos_le {p : ℕ} (hp1 : 1 ≤ p) (hp3 : p ≤ 3)
    {ψ : EuclVec → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    {M0 M1 M2 : ℝ} (hM0 : 0 ≤ M0) (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2)
    (h0 : ∀ w : EuclVec, ‖w‖ = 1 → ‖ψ w‖ ≤ M0)
    (h1 : ∀ a : Fin 3, ∀ w : EuclVec, ‖w‖ = 1 → ‖pderivE a ψ w‖ ≤ M1)
    (h2 : ∀ a b : Fin 3, ∀ w : EuclVec, ‖w‖ = 1 → ‖pderivE a (pderivE b ψ) w‖ ≤ M2)
    (ζ : EuclVec) :
    (1 + ‖ζ‖) ^ 2 * ‖𝓕 (radKernel p ψ) ζ‖ ≤ C_Kp * (M0 + M1 + M2) := by
  by_cases hp_eq1 : p = 1
  ·
    subst hp_eq1
    have hord1 := norm_fourier_radKernel_ord1_le (p := 1) (by norm_num) hψ hM0 hM1 h0 h1 ζ
    have hcoord : ∀ a : Fin 3,
        2 * π * |ζ a| * (1 + ‖ζ‖) * ‖𝓕 (radKernel 1 ψ) ζ‖ ≤
          (3 * C_ann + 12 * C_K0) * (M0 + M1 + M2) := fun a => by
      have hint_sum : Integrable (fun z => annRem 1 a ψ z + radKernel 0 (angDeriv 1 a ψ) z) volume :=
        (annRem_integrable 1 a hψ.continuous).add
          (radKernel_integrable 0 (angDeriv_contDiff hψ 1 a).continuous)
      have hibp := fourier_pderiv_of_punctured
        (fun z hz => radKernel_eq_zero_of_gt_three 1 ψ hz)
        (radKernel_integrable 1 hψ.continuous) hint_sum
        (fun z hz => hasDerivAt_radKernel_pos (by norm_num) hψ a hz) ζ
      have hf_add : 𝓕 (fun z => annRem 1 a ψ z + radKernel 0 (angDeriv 1 a ψ) z) ζ =
          𝓕 (annRem 1 a ψ) ζ + 𝓕 (radKernel 0 (angDeriv 1 a ψ)) ζ := by
        rw [Real.fourier_eq', Real.fourier_eq', Real.fourier_eq']
        have h1' := (Real.fourierIntegral_convergent_iff (V := EuclVec) (E := ℂ) (μ := volume) ζ).mpr
          (annRem_integrable 1 a hψ.continuous)
        have h2' := (Real.fourierIntegral_convergent_iff (V := EuclVec) (E := ℂ) (μ := volume) ζ).mpr
          (radKernel_integrable 0 (angDeriv_contDiff hψ 1 a).continuous)
        have h1'' : Integrable (fun z : EuclVec => Complex.exp (↑(-2 * π * ⟪z, ζ⟫) * Complex.I) • annRem 1 a ψ z) volume :=
          h1'.congr (Eventually.of_forall fun z => by simp [Circle.smul_def, Real.fourierChar_apply, mul_neg, neg_mul])
        have h2'' : Integrable (fun z : EuclVec => Complex.exp (↑(-2 * π * ⟪z, ζ⟫) * Complex.I) • radKernel 0 (angDeriv 1 a ψ) z) volume :=
          h2'.congr (Eventually.of_forall fun z => by simp [Circle.smul_def, Real.fourierChar_apply, mul_neg, neg_mul])
        rw [← integral_add h1'' h2'']
        exact integral_congr_ae (Eventually.of_forall fun z => by simp only [smul_eq_mul]; ring)
      have hnorm_eq : 2 * π * |ζ a| * ‖𝓕 (radKernel 1 ψ) ζ‖ =
          ‖𝓕 (annRem 1 a ψ) ζ + 𝓕 (radKernel 0 (angDeriv 1 a ψ)) ζ‖ := by
        rw [← hf_add, ← hibp, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
            abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      have hrew : 2 * π * |ζ a| * (1 + ‖ζ‖) * ‖𝓕 (radKernel 1 ψ) ζ‖ =
          (1 + ‖ζ‖) * (2 * π * |ζ a| * ‖𝓕 (radKernel 1 ψ) ζ‖) := by ring
      rw [hrew, hnorm_eq]
      have htri : (1 + ‖ζ‖) * ‖𝓕 (annRem 1 a ψ) ζ + 𝓕 (radKernel 0 (angDeriv 1 a ψ)) ζ‖ ≤
          (1 + ‖ζ‖) * ‖𝓕 (annRem 1 a ψ) ζ‖ + (1 + ‖ζ‖) * ‖𝓕 (radKernel 0 (angDeriv 1 a ψ)) ζ‖ := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
      have hb_ann : (1 + ‖ζ‖) * ‖𝓕 (annRem 1 a ψ) ζ‖ ≤ 3 * C_ann * (M0 + M1) := by
        simpa [pow_one, mul_comm, mul_assoc] using norm_fourier_annRem_le (p := 1) (by norm_num) a hψ hM0 hM1 h0 h1 ζ
      have hb_K0 : (1 + ‖ζ‖) * ‖𝓕 (radKernel 0 (angDeriv 1 a ψ)) ζ‖ ≤
          C_K0 * ((2 * M0 + 4 * M1) + (2 * M0 + 8 * M1 + 4 * M2)) :=
        norm_fourier_radKernel_zero_le (angDeriv_contDiff hψ 1 a) (by positivity) (by positivity)
          (fun w hw => norm_angDeriv_le hM0 hM1 h0 h1 (by norm_num) a hw)
          (fun c w hw => norm_pderivE_angDeriv_le hM0 hM1 hM2 hψ h0 h1 h2 (by norm_num) a c hw) ζ
      have := C_ann_pos; have := C_K0_pos
      nlinarith
    have hsum : ‖ζ‖ * (1 + ‖ζ‖) * ‖𝓕 (radKernel 1 ψ) ζ‖ ≤
        (3 * (3 * C_ann + 12 * C_K0) / (2 * π)) * (M0 + M1 + M2) := by
      have h2pi : (0 : ℝ) < 2 * π := by positivity
      have hstep : 2 * π * (‖ζ‖ * (1 + ‖ζ‖) * ‖𝓕 (radKernel 1 ψ) ζ‖) ≤
          2 * π * ((3 * (3 * C_ann + 12 * C_K0) / (2 * π)) * (M0 + M1 + M2)) := by
        calc
          2 * π * (‖ζ‖ * (1 + ‖ζ‖) * ‖𝓕 (radKernel 1 ψ) ζ‖)
              ≤ 2 * π * ((∑ a : Fin 3, |ζ a|) * (1 + ‖ζ‖) * ‖𝓕 (radKernel 1 ψ) ζ‖) := by
                gcongr; exact norm_le_sum_abs_euclVec ζ
          _ = ∑ a : Fin 3, 2 * π * |ζ a| * (1 + ‖ζ‖) * ‖𝓕 (radKernel 1 ψ) ζ‖ := by
                rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
                exact Finset.sum_congr rfl fun a _ => by ring
          _ ≤ ∑ _a : Fin 3, (3 * C_ann + 12 * C_K0) * (M0 + M1 + M2) :=
                Finset.sum_le_sum fun a _ => hcoord a
          _ = 3 * ((3 * C_ann + 12 * C_K0) * (M0 + M1 + M2)) := by simp
          _ = 2 * π * ((3 * (3 * C_ann + 12 * C_K0) / (2 * π)) * (M0 + M1 + M2)) := by
                field_simp [h2pi.ne']
      exact le_of_mul_le_mul_left hstep h2pi
    have hsplit : (1 + ‖ζ‖) ^ 2 * ‖𝓕 (radKernel 1 ψ) ζ‖ =
        (1 + ‖ζ‖) * ‖𝓕 (radKernel 1 ψ) ζ‖ + ‖ζ‖ * (1 + ‖ζ‖) * ‖𝓕 (radKernel 1 ψ) ζ‖ := by ring
    rw [hsplit]
    have := C_K_ord1_pos; have := C_ann_pos; have := C_K0_pos; have := M_chi1_pos; have := M_chi2_pos
    unfold C_Kp
    have hrest : (0 : ℝ) ≤ 2 * (12 * π * 27 +
        3 * (216 * (M_chi2 + 3 * M_chi1) * 27 * 4 + 216 * M_chi1 * 27 * 4 + 12 * π * 27 * 40) / (4 * π ^ 2)) := by
      positivity
    nlinarith
  ·
    have hp2 : 2 ≤ p := by omega
    have h3p : (3 : ℝ) ^ p ≤ 27 := by
      have : (3 : ℝ) ^ p ≤ (3 : ℝ) ^ 3 := pow_le_pow_right₀ (by norm_num) hp3
      norm_num at this; exact this
    have h3pm1 : (3 : ℝ) ^ (p - 1) ≤ 27 := by
      have : (3 : ℝ) ^ (p - 1) ≤ (3 : ℝ) ^ 3 := pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at this; exact this
    have h3pm2 : (3 : ℝ) ^ (p - 2) ≤ 27 := by
      have : (3 : ℝ) ^ (p - 2) ≤ (3 : ℝ) ^ 3 := pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at this; exact this
    have hL1 : ‖𝓕 (radKernel p ψ) ζ‖ ≤ 12 * π * 27 * M0 :=
      (Real.norm_fourier_le_integral_norm _ ζ).trans
        ((integral_norm_radKernel_le p hψ.continuous hM0 h0).trans (by gcongr))
    have hcoord2 : ∀ a : Fin 3,
        4 * π ^ 2 * (ζ a) ^ 2 * ‖𝓕 (radKernel p ψ) ζ‖ ≤
          (216 * (M_chi2 + 3 * M_chi1) * 27 * 4 + 216 * M_chi1 * 27 * 4 + 12 * π * 27 * 40) *
            (M0 + M1 + M2) := fun a => by
      have hint_sum1 : Integrable (fun z => annRem p a ψ z + radKernel (p - 1) (angDeriv p a ψ) z) volume :=
        (annRem_integrable p a hψ.continuous).add
          (radKernel_integrable (p - 1) (angDeriv_contDiff hψ p a).continuous)
      have hibp1 := fourier_pderiv_of_punctured
        (fun z hz => radKernel_eq_zero_of_gt_three p ψ hz)
        (radKernel_integrable p hψ.continuous) hint_sum1
        (fun z hz => hasDerivAt_radKernel_pos hp1 hψ a hz) ζ
      have hf_add : 𝓕 (fun z => annRem p a ψ z + radKernel (p - 1) (angDeriv p a ψ) z) ζ =
          𝓕 (annRem p a ψ) ζ + 𝓕 (radKernel (p - 1) (angDeriv p a ψ)) ζ := by
        rw [Real.fourier_eq', Real.fourier_eq', Real.fourier_eq']
        have h1' := (Real.fourierIntegral_convergent_iff (V := EuclVec) (E := ℂ) (μ := volume) ζ).mpr
          (annRem_integrable p a hψ.continuous)
        have h2' := (Real.fourierIntegral_convergent_iff (V := EuclVec) (E := ℂ) (μ := volume) ζ).mpr
          (radKernel_integrable (p - 1) (angDeriv_contDiff hψ p a).continuous)
        have h1'' : Integrable (fun z : EuclVec => Complex.exp (↑(-2 * π * ⟪z, ζ⟫) * Complex.I) • annRem p a ψ z) volume :=
          h1'.congr (Eventually.of_forall fun z => by simp [Circle.smul_def, Real.fourierChar_apply, mul_neg, neg_mul])
        have h2'' : Integrable (fun z : EuclVec => Complex.exp (↑(-2 * π * ⟪z, ζ⟫) * Complex.I) • radKernel (p - 1) (angDeriv p a ψ) z) volume :=
          h2'.congr (Eventually.of_forall fun z => by simp [Circle.smul_def, Real.fourierChar_apply, mul_neg, neg_mul])
        rw [← integral_add h1'' h2'']
        exact integral_congr_ae (Eventually.of_forall fun z => by simp only [smul_eq_mul]; ring)
      have h1_eq : 2 * π * |ζ a| * ‖𝓕 (radKernel p ψ) ζ‖ ≤
          ‖𝓕 (annRem p a ψ) ζ‖ + ‖𝓕 (radKernel (p - 1) (angDeriv p a ψ)) ζ‖ := by
        have hnorm_eq : 2 * π * |ζ a| * ‖𝓕 (radKernel p ψ) ζ‖ =
            ‖𝓕 (annRem p a ψ) ζ + 𝓕 (radKernel (p - 1) (angDeriv p a ψ)) ζ‖ := by
          rw [← hf_add, ← hibp1, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
              abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
        rw [hnorm_eq]
        exact norm_add_le _ _
      have hmul_eq : 4 * π ^ 2 * (ζ a) ^ 2 * ‖𝓕 (radKernel p ψ) ζ‖ =
          (2 * π * |ζ a|) * (2 * π * |ζ a| * ‖𝓕 (radKernel p ψ) ζ‖) := by
        rw [← sq_abs (ζ a)]; ring
      rw [hmul_eq]
      have hstep1 : (2 * π * |ζ a|) * (2 * π * |ζ a| * ‖𝓕 (radKernel p ψ) ζ‖) ≤
          2 * π * |ζ a| * ‖𝓕 (annRem p a ψ) ζ‖ +
          2 * π * |ζ a| * ‖𝓕 (radKernel (p - 1) (angDeriv p a ψ)) ζ‖ := by
        have hle := mul_le_mul_of_nonneg_left h1_eq (by positivity : (0 : ℝ) ≤ 2 * π * |ζ a|)
        linarith
      have hb_ann : 2 * π * |ζ a| * ‖𝓕 (annRem p a ψ) ζ‖ ≤
          216 * (M_chi2 + 3 * M_chi1) * 27 * (M0 + 4 * M1) :=
        (norm_fourier_annRem_deriv_bound hp3 a a hψ hM0 hM1 h0 h1 ζ).trans
          (by have := M_chi1_pos; have := M_chi2_pos; gcongr)

      set ψ1 := angDeriv p a ψ
      have hψ1_cd : ContDiff ℝ ∞ ψ1 := angDeriv_contDiff hψ p a
      have hp1' : 1 ≤ p - 1 := by omega
      have hψ1_0 : ∀ w : EuclVec, ‖w‖ = 1 → ‖ψ1 w‖ ≤ 2 * M0 + 4 * M1 :=
        fun w hw => norm_angDeriv_le hM0 hM1 h0 h1 hp3 a hw
      have hψ1_1 : ∀ c : Fin 3, ∀ w : EuclVec, ‖w‖ = 1 → ‖pderivE c ψ1 w‖ ≤ 2 * M0 + 8 * M1 + 4 * M2 :=
        fun c w hw => norm_pderivE_angDeriv_le hM0 hM1 hM2 hψ h0 h1 h2 hp3 a c hw
      have hint_sum2 : Integrable (fun z => annRem (p - 1) a ψ1 z + radKernel (p - 1 - 1) (angDeriv (p - 1) a ψ1) z) volume :=
        (annRem_integrable (p - 1) a hψ1_cd.continuous).add
          (radKernel_integrable (p - 1 - 1) (angDeriv_contDiff hψ1_cd (p - 1) a).continuous)
      have hibp2 := fourier_pderiv_of_punctured
        (fun z hz => radKernel_eq_zero_of_gt_three (p - 1) ψ1 hz)
        (radKernel_integrable (p - 1) hψ1_cd.continuous) hint_sum2
        (fun z hz => hasDerivAt_radKernel_pos hp1' hψ1_cd a hz) ζ
      have hb_K : 2 * π * |ζ a| * ‖𝓕 (radKernel (p - 1) ψ1) ζ‖ ≤
          216 * M_chi1 * 27 * (2 * M0 + 4 * M1) +
            12 * π * 27 * (2 * (2 * M0 + 4 * M1) + 4 * (2 * M0 + 8 * M1 + 4 * M2)) := by
        have hnorm_eq : 2 * π * |ζ a| * ‖𝓕 (radKernel (p - 1) ψ1) ζ‖ =
            ‖𝓕 (fun z => annRem (p - 1) a ψ1 z + radKernel (p - 1 - 1) (angDeriv (p - 1) a ψ1) z) ζ‖ := by
          rw [← hibp2, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
              abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
        rw [hnorm_eq]
        refine (Real.norm_fourier_le_integral_norm _ ζ).trans ?_
        have hint1 := (annRem_integrable (p - 1) a hψ1_cd.continuous).norm
        have hint2 := (radKernel_integrable (p - 1 - 1) (angDeriv_contDiff hψ1_cd (p - 1) a).continuous).norm
        have hint12 : Integrable (fun z => ‖annRem (p - 1) a ψ1 z‖ + ‖radKernel (p - 1 - 1) (angDeriv (p - 1) a ψ1) z‖) volume :=
          hint1.add hint2
        have hadd_le : ∫ z, ‖annRem (p - 1) a ψ1 z + radKernel (p - 1 - 1) (angDeriv (p - 1) a ψ1) z‖ ≤
            (∫ z, ‖annRem (p - 1) a ψ1 z‖) + (∫ z, ‖radKernel (p - 1 - 1) (angDeriv (p - 1) a ψ1) z‖) := by
          rw [← integral_add hint1 hint2]
          exact integral_mono hint_sum2.norm hint12 fun z => norm_add_le _ _
        have hba : ∫ z, ‖annRem (p - 1) a ψ1 z‖ ≤ 216 * M_chi1 * 27 * (2 * M0 + 4 * M1) :=
          (integral_norm_annRem_le (p - 1) a hψ1_cd.continuous (by positivity) hψ1_0).trans
            (by have := M_chi1_pos; gcongr)
        have hbk : ∫ z, ‖radKernel (p - 1 - 1) (angDeriv (p - 1) a ψ1) z‖ ≤
            12 * π * 27 * (2 * (2 * M0 + 4 * M1) + 4 * (2 * M0 + 8 * M1 + 4 * M2)) := by
          have hsub_eq : p - 1 - 1 = p - 2 := by omega
          have h3' : (3 : ℝ) ^ (p - 1 - 1) ≤ 27 := by rw [hsub_eq]; exact h3pm2
          exact (integral_norm_radKernel_le (p - 1 - 1) (angDeriv_contDiff hψ1_cd (p - 1) a).continuous
            (by positivity) (fun w hw => norm_angDeriv_le (by positivity) (by positivity) hψ1_0 hψ1_1 (by omega) a hw)).trans
            (by gcongr)
        linarith
      have := M_chi1_pos; have := M_chi2_pos
      nlinarith [Real.pi_pos]
    have hsum_sq : ‖ζ‖ ^ 2 * ‖𝓕 (radKernel p ψ) ζ‖ ≤
        (3 * (216 * (M_chi2 + 3 * M_chi1) * 27 * 4 + 216 * M_chi1 * 27 * 4 + 12 * π * 27 * 40) / (4 * π ^ 2)) *
          (M0 + M1 + M2) := by
      have h4pi : (0 : ℝ) < 4 * π ^ 2 := by positivity
      have hstep : 4 * π ^ 2 * (‖ζ‖ ^ 2 * ‖𝓕 (radKernel p ψ) ζ‖) ≤
          4 * π ^ 2 * ((3 * (216 * (M_chi2 + 3 * M_chi1) * 27 * 4 + 216 * M_chi1 * 27 * 4 + 12 * π * 27 * 40) / (4 * π ^ 2)) *
            (M0 + M1 + M2)) := by
        rw [← sum_sq_euclVec ζ, Finset.sum_mul, Finset.mul_sum]
        calc
          ∑ a : Fin 3, 4 * π ^ 2 * ((ζ a) ^ 2 * ‖𝓕 (radKernel p ψ) ζ‖)
              = ∑ a : Fin 3, 4 * π ^ 2 * (ζ a) ^ 2 * ‖𝓕 (radKernel p ψ) ζ‖ :=
                Finset.sum_congr rfl fun a _ => by ring
          _ ≤ ∑ _a : Fin 3, (216 * (M_chi2 + 3 * M_chi1) * 27 * 4 + 216 * M_chi1 * 27 * 4 + 12 * π * 27 * 40) *
                (M0 + M1 + M2) := Finset.sum_le_sum fun a _ => hcoord2 a
          _ = 3 * ((216 * (M_chi2 + 3 * M_chi1) * 27 * 4 + 216 * M_chi1 * 27 * 4 + 12 * π * 27 * 40) *
                (M0 + M1 + M2)) := by simp
          _ = 4 * π ^ 2 * ((3 * (216 * (M_chi2 + 3 * M_chi1) * 27 * 4 + 216 * M_chi1 * 27 * 4 + 12 * π * 27 * 40) / (4 * π ^ 2)) *
                (M0 + M1 + M2)) := by
                field_simp [h4pi.ne']
      exact le_of_mul_le_mul_left hstep h4pi
    have hsq_le : (1 + ‖ζ‖) ^ 2 ≤ 2 * (1 + ‖ζ‖ ^ 2) := by nlinarith [sq_nonneg (1 - ‖ζ‖)]
    have hcomb : (1 + ‖ζ‖) ^ 2 * ‖𝓕 (radKernel p ψ) ζ‖ ≤
        2 * (‖𝓕 (radKernel p ψ) ζ‖ + ‖ζ‖ ^ 2 * ‖𝓕 (radKernel p ψ) ζ‖) := by
      have := mul_le_mul_of_nonneg_right hsq_le (norm_nonneg (𝓕 (radKernel p ψ) ζ))
      linarith
    refine hcomb.trans ?_
    have := C_K_ord1_pos; have := C_ann_pos; have := C_K0_pos; have := M_chi1_pos; have := M_chi2_pos
    unfold C_Kp
    have hrest : (0 : ℝ) ≤ C_K_ord1 + 3 * (3 * C_ann + 12 * C_K0) / (2 * π) := by positivity
    nlinarith [Real.pi_pos]

lemma pderivE_convolution_right {K f : EuclVec → ℂ} (hK : Integrable K volume)
    (hf_cd : ContDiff ℝ ∞ f) (hf_cs : HasCompactSupport f) (a : Fin 3) (x : EuclVec) :
    pderivE a (K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] f) x =
      (K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] (pderivE a f)) x := by
  have hfd := hf_cs.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℂ)
    hK.locallyIntegrable (hf_cd.of_le (by simp)) x
  have heq : pderivE a (K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] f) x =
      ((K ⋆[(ContinuousLinearMap.mul ℝ ℂ).precompR EuclVec, volume] fderiv ℝ f) x) (e3 a) := by
    unfold pderivE; rw [hfd.fderiv]
  rw [heq]
  unfold MeasureTheory.convolution
  have hint : Integrable (fun t : EuclVec =>
      ((ContinuousLinearMap.mul ℝ ℂ).precompR EuclVec) (K t) (fderiv ℝ f (x - t))) volume :=
    (hf_cs.fderiv ℝ).convolutionExists_right ((ContinuousLinearMap.mul ℝ ℂ).precompR EuclVec)
      hK.locallyIntegrable (hf_cd.continuous_fderiv (by simp)) x
  rw [ContinuousLinearMap.integral_apply hint (e3 a)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  rfl

theorem integral_norm_sq_conv_le {K f : EuclVec → ℂ}
    (hK_int : Integrable K volume) (hK_cs : HasCompactSupport K)
    (hf_cd : ContDiff ℝ ∞ f) (hf_cs : HasCompactSupport f)
    {B : ℝ} (hFB : ∀ ζ : EuclVec, ‖𝓕 K ζ‖ ≤ B) :
    ∫ x : EuclVec, ‖(K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] f) x‖ ^ 2 ≤
      B ^ 2 * ∫ x : EuclVec, ‖f x‖ ^ 2 := by
  have hconv_cd : ContDiff ℝ ∞ (K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] f) :=
    hf_cs.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ) hK_int.locallyIntegrable hf_cd
  have hconv_cs : HasCompactSupport (K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] f) :=
    hK_cs.convolution (ContinuousLinearMap.mul ℝ ℂ) hf_cs
  let gS : 𝓢(EuclVec, ℂ) := hconv_cs.toSchwartzMap hconv_cd
  let fS : 𝓢(EuclVec, ℂ) := hf_cs.toSchwartzMap hf_cd
  have hf_int : Integrable f volume := hf_cd.continuous.integrable_of_hasCompactSupport hf_cs
  have hF_gS : ∀ ζ : EuclVec, 𝓕 gS ζ = 𝓕 K ζ * 𝓕 fS ζ := fun ζ => by
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
    have hmul : (K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] f) =
        (K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) := rfl
    change 𝓕 (K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] f) ζ = 𝓕 K ζ * 𝓕 f ζ
    rw [hmul, Real.fourier_mul_convolution_eq hK_int hf_int ζ]
  have hpl_g : ∫ x : EuclVec, ‖(K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] f) x‖ ^ 2 =
      ∫ ζ : EuclVec, ‖𝓕 gS ζ‖ ^ 2 := (SchwartzMap.integral_norm_sq_fourier gS).symm
  have hpl_f : ∫ x : EuclVec, ‖f x‖ ^ 2 = ∫ ζ : EuclVec, ‖𝓕 fS ζ‖ ^ 2 :=
    (SchwartzMap.integral_norm_sq_fourier fS).symm
  rw [hpl_g, hpl_f, ← integral_const_mul]
  have hint_g : Integrable (fun ζ : EuclVec => ‖𝓕 gS ζ‖ ^ 2) volume :=
    (((𝓕 gS).memLp 2 (by norm_num) volume).integrable_norm_rpow (by norm_num) (by norm_num)).congr
      (Eventually.of_forall fun ζ => by simp)
  have hint_f : Integrable (fun ζ : EuclVec => ‖𝓕 fS ζ‖ ^ 2) volume :=
    (((𝓕 fS).memLp 2 (by norm_num) volume).integrable_norm_rpow (by norm_num) (by norm_num)).congr
      (Eventually.of_forall fun ζ => by simp)
  refine integral_mono hint_g (hint_f.const_mul (B ^ 2)) fun ζ => ?_
  rw [hF_gS ζ, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hFB ζ) 2) (sq_nonneg _)

theorem integral_norm_sq_pderivE_conv_le {K f : EuclVec → ℂ}
    (hK_int : Integrable K volume) (hK_cs : HasCompactSupport K)
    (hf_cd : ContDiff ℝ ∞ f) (hf_cs : HasCompactSupport f)
    (a : Fin 3) {B : ℝ}
    (hFB : ∀ ζ : EuclVec, (1 + ‖ζ‖) * ‖𝓕 K ζ‖ ≤ B) :
    ∫ x : EuclVec, ‖pderivE a (K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] f) x‖ ^ 2 ≤
      (2 * π * B) ^ 2 * ∫ x : EuclVec, ‖f x‖ ^ 2 := by
  have hconv_cd : ContDiff ℝ ∞ (K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] f) :=
    hf_cs.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ) hK_int.locallyIntegrable hf_cd
  have hconv_cs : HasCompactSupport (K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] f) :=
    hK_cs.convolution (ContinuousLinearMap.mul ℝ ℂ) hf_cs
  have hf_int : Integrable f volume := hf_cd.continuous.integrable_of_hasCompactSupport hf_cs
  let gS : 𝓢(EuclVec, ℂ) := hconv_cs.toSchwartzMap hconv_cd
  let fS : 𝓢(EuclVec, ℂ) := hf_cs.toSchwartzMap hf_cd
  let dgS : 𝓢(EuclVec, ℂ) := LineDeriv.lineDerivOp (e3 a) gS
  have hdg_val : ∀ x : EuclVec, dgS x = pderivE a (K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] f) x := fun x => by
    dsimp only [dgS]
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]; rfl
  have hF_dg : ∀ ζ : EuclVec, 𝓕 dgS ζ = ((2 * π * ζ a : ℝ) * Complex.I) * (𝓕 K ζ * 𝓕 fS ζ) := fun ζ => by
    dsimp only [dgS]
    rw [SchwartzMap.fourier_lineDerivOp_eq]
    have hmul : (K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] f) =
        (K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) := rfl
    have hFg : 𝓕 gS ζ = 𝓕 K ζ * 𝓕 fS ζ := by
      rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
      change 𝓕 (K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] f) ζ = 𝓕 K ζ * 𝓕 f ζ
      rw [hmul, Real.fourier_mul_convolution_eq hK_int hf_int ζ]
    have htemp : (inner ℝ · (e3 a)).HasTemperateGrowth := ((innerSL ℝ).flip (e3 a)).hasTemperateGrowth
    rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply htemp, smul_eq_mul,
      inner_e3_right, Complex.real_smul, hFg]
    push_cast; ring
  have hpl_dg : ∫ x : EuclVec, ‖pderivE a (K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] f) x‖ ^ 2 =
      ∫ ζ : EuclVec, ‖𝓕 dgS ζ‖ ^ 2 := by
    rw [integral_congr_ae (Eventually.of_forall fun x => by rw [← hdg_val x])]
    exact (SchwartzMap.integral_norm_sq_fourier dgS).symm
  have hpl_f : ∫ x : EuclVec, ‖f x‖ ^ 2 = ∫ ζ : EuclVec, ‖𝓕 fS ζ‖ ^ 2 :=
    (SchwartzMap.integral_norm_sq_fourier fS).symm
  rw [hpl_dg, hpl_f, ← integral_const_mul]
  have hint_dg : Integrable (fun ζ : EuclVec => ‖𝓕 dgS ζ‖ ^ 2) volume :=
    (((𝓕 dgS).memLp 2 (by norm_num) volume).integrable_norm_rpow (by norm_num) (by norm_num)).congr
      (Eventually.of_forall fun ζ => by simp)
  have hint_f : Integrable (fun ζ : EuclVec => ‖𝓕 fS ζ‖ ^ 2) volume :=
    (((𝓕 fS).memLp 2 (by norm_num) volume).integrable_norm_rpow (by norm_num) (by norm_num)).congr
      (Eventually.of_forall fun ζ => by simp)
  refine integral_mono hint_dg (hint_f.const_mul ((2 * π * B) ^ 2)) fun ζ => ?_
  rw [hF_dg ζ, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
      abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
  have hmult : 2 * π * |ζ a| * ‖𝓕 K ζ‖ ≤ 2 * π * B := by
    have h1 : |ζ a| ≤ 1 + ‖ζ‖ := (norm_apply_le_norm_euclVec ζ a).trans (by linarith)
    calc
      2 * π * |ζ a| * ‖𝓕 K ζ‖ = 2 * π * (|ζ a| * ‖𝓕 K ζ‖) := by ring
      _ ≤ 2 * π * ((1 + ‖ζ‖) * ‖𝓕 K ζ‖) := by gcongr
      _ ≤ 2 * π * B := by gcongr; exact hFB ζ
  have hsq : (2 * π * |ζ a| * ‖𝓕 K ζ‖) ^ 2 ≤ (2 * π * B) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hmult 2
  have heq : (2 * π * |ζ a| * (‖𝓕 K ζ‖ * ‖𝓕 fS ζ‖)) ^ 2 =
      (2 * π * |ζ a| * ‖𝓕 K ζ‖) ^ 2 * ‖𝓕 fS ζ‖ ^ 2 := by ring
  rw [heq]
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

theorem integral_norm_sq_pderivE2_conv_le {K f : EuclVec → ℂ}
    (hK_int : Integrable K volume) (hK_cs : HasCompactSupport K)
    (hf_cd : ContDiff ℝ ∞ f) (hf_cs : HasCompactSupport f)
    (a b : Fin 3) {B : ℝ}
    (hFB : ∀ ζ : EuclVec, (1 + ‖ζ‖) ^ 2 * ‖𝓕 K ζ‖ ≤ B) :
    ∫ x : EuclVec, ‖pderivE b (pderivE a (K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] f)) x‖ ^ 2 ≤
      (4 * π ^ 2 * B) ^ 2 * ∫ x : EuclVec, ‖f x‖ ^ 2 := by
  have hconv_cd : ContDiff ℝ ∞ (K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] f) :=
    hf_cs.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ) hK_int.locallyIntegrable hf_cd
  have hconv_cs : HasCompactSupport (K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] f) :=
    hK_cs.convolution (ContinuousLinearMap.mul ℝ ℂ) hf_cs
  have hf_int : Integrable f volume := hf_cd.continuous.integrable_of_hasCompactSupport hf_cs
  let gS : 𝓢(EuclVec, ℂ) := hconv_cs.toSchwartzMap hconv_cd
  let fS : 𝓢(EuclVec, ℂ) := hf_cs.toSchwartzMap hf_cd
  let dgS : 𝓢(EuclVec, ℂ) := LineDeriv.lineDerivOp (e3 a) gS
  let d2gS : 𝓢(EuclVec, ℂ) := LineDeriv.lineDerivOp (e3 b) dgS
  have hd2g_val : ∀ x : EuclVec,
      d2gS x = pderivE b (pderivE a (K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] f)) x := fun x => by
    dsimp only [d2gS]
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have hfun : (dgS : EuclVec → ℂ) = pderivE a (K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] f) :=
      funext fun y => by dsimp only [dgS]; rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]; rfl
    rw [hfun]; rfl
  have hF_d2g : ∀ ζ : EuclVec,
      𝓕 d2gS ζ = ((2 * π * ζ b : ℝ) * Complex.I) * (((2 * π * ζ a : ℝ) * Complex.I) * (𝓕 K ζ * 𝓕 fS ζ)) := fun ζ => by
    dsimp only [d2gS, dgS]
    rw [SchwartzMap.fourier_lineDerivOp_eq, SchwartzMap.fourier_lineDerivOp_eq]
    have hmul : (K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] f) =
        (K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) := rfl
    have hFg : 𝓕 gS ζ = 𝓕 K ζ * 𝓕 fS ζ := by
      rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
      change 𝓕 (K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] f) ζ = 𝓕 K ζ * 𝓕 f ζ
      rw [hmul, Real.fourier_mul_convolution_eq hK_int hf_int ζ]
    have hta : (inner ℝ · (e3 a)).HasTemperateGrowth := ((innerSL ℝ).flip (e3 a)).hasTemperateGrowth
    have htb : (inner ℝ · (e3 b)).HasTemperateGrowth := ((innerSL ℝ).flip (e3 b)).hasTemperateGrowth
    rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply htb, smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply hta, inner_e3_right, inner_e3_right,
      Complex.real_smul, Complex.real_smul, smul_eq_mul, smul_eq_mul, hFg]
    push_cast; ring
  have hpl_d2g : ∫ x : EuclVec, ‖pderivE b (pderivE a (K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] f)) x‖ ^ 2 =
      ∫ ζ : EuclVec, ‖𝓕 d2gS ζ‖ ^ 2 := by
    rw [integral_congr_ae (Eventually.of_forall fun x => by rw [← hd2g_val x])]
    exact (SchwartzMap.integral_norm_sq_fourier d2gS).symm
  have hpl_f : ∫ x : EuclVec, ‖f x‖ ^ 2 = ∫ ζ : EuclVec, ‖𝓕 fS ζ‖ ^ 2 :=
    (SchwartzMap.integral_norm_sq_fourier fS).symm
  rw [hpl_d2g, hpl_f, ← integral_const_mul]
  have hint_d2g : Integrable (fun ζ : EuclVec => ‖𝓕 d2gS ζ‖ ^ 2) volume :=
    (((𝓕 d2gS).memLp 2 (by norm_num) volume).integrable_norm_rpow (by norm_num) (by norm_num)).congr
      (Eventually.of_forall fun ζ => by simp)
  have hint_f : Integrable (fun ζ : EuclVec => ‖𝓕 fS ζ‖ ^ 2) volume :=
    (((𝓕 fS).memLp 2 (by norm_num) volume).integrable_norm_rpow (by norm_num) (by norm_num)).congr
      (Eventually.of_forall fun ζ => by simp)
  refine integral_mono hint_d2g (hint_f.const_mul ((4 * π ^ 2 * B) ^ 2)) fun ζ => ?_
  have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
  rw [hF_d2g ζ, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Complex.norm_I, mul_one, mul_one,
      abs_mul (2 * π), abs_mul (2 * π), abs_of_pos h2pi_pos]
  have hmult : (2 * π * |ζ b|) * (2 * π * |ζ a|) * ‖𝓕 K ζ‖ ≤ 4 * π ^ 2 * B := by
    have ha : |ζ a| ≤ 1 + ‖ζ‖ := (norm_apply_le_norm_euclVec ζ a).trans (by linarith)
    have hb : |ζ b| ≤ 1 + ‖ζ‖ := (norm_apply_le_norm_euclVec ζ b).trans (by linarith)
    have hab : |ζ b| * |ζ a| ≤ (1 + ‖ζ‖) ^ 2 := by
      have := mul_le_mul hb ha (abs_nonneg _) (by positivity)
      simpa [sq] using this
    calc
      (2 * π * |ζ b|) * (2 * π * |ζ a|) * ‖𝓕 K ζ‖
          = 4 * π ^ 2 * ((|ζ b| * |ζ a|) * ‖𝓕 K ζ‖) := by ring
      _ ≤ 4 * π ^ 2 * ((1 + ‖ζ‖) ^ 2 * ‖𝓕 K ζ‖) := by gcongr
      _ ≤ 4 * π ^ 2 * B := by gcongr; exact hFB ζ
  have hsq : ((2 * π * |ζ b|) * (2 * π * |ζ a|) * ‖𝓕 K ζ‖) ^ 2 ≤ (4 * π ^ 2 * B) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hmult 2
  have heq : (2 * π * |ζ b| * (2 * π * |ζ a| * (‖𝓕 K ζ‖ * ‖𝓕 fS ζ‖))) ^ 2 =
      ((2 * π * |ζ b|) * (2 * π * |ζ a|) * ‖𝓕 K ζ‖) ^ 2 * ‖𝓕 fS ζ‖ ^ 2 := by ring
  rw [heq]
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

end Gromov.Physics.Einstein.FlatCorrection
end
