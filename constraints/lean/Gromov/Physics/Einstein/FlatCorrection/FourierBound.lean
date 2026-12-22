module

public import Gromov.Physics.Einstein.FlatCorrection.BogovskiiSmooth
public import Gromov.Physics.Einstein.FlatCorrection.KernelFourier

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators Matrix Topology RealInnerProductSpace FourierTransform SchwartzMap Convolution
open Filter Topology Set MeasureTheory Real
open Gromov.Physics Gromov.Physics.Einstein

namespace Gromov.Physics.Einstein.FlatCorrection

private lemma contDiff_pderivE (a : Fin 3) {ψ : EuclVec → ℂ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (pderivE a ψ) :=
  pderivE_contDiff hψ a

private lemma hasCompactSupport_pderivE {f : EuclVec → ℂ} (a : Fin 3) (hf : HasCompactSupport f) :
    HasCompactSupport (pderivE a f) :=
  (hf.fderiv ℝ).comp_left (g := fun L : EuclVec →L[ℝ] ℂ => L (e3 a)) rfl

private lemma pderiv_clm_comp {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V →L[ℝ] W)
    {f : Vec 3 → V} (hf : ContDiff ℝ ∞ f) (a : Fin 3) (x : Vec 3) :
    pderiv a (fun y => L (f y)) x = L (pderiv a f x) := by
  have h : HasFDerivAt (fun y => L (f y)) (L.comp (fderiv ℝ f x)) x :=
    L.hasFDerivAt.comp x (hf.differentiable (by simp) x).hasFDerivAt
  change fderiv ℝ (fun y => L (f y)) x (eVec a) = L (fderiv ℝ f x (eVec a))
  rw [h.fderiv]
  rfl

private lemma unitBall_subset_closedBallE : unitBall ⊆ closedBallE 1 :=
  fun x hx => le_of_lt ((mem_unitBall_iff_euclNorm x).mp hx)

private lemma hasDerivAt_ofReal_comp {g : ℝ → ℝ} {g' t : ℝ} (h : HasDerivAt g g' t) :
    HasDerivAt (fun s => (g s : ℂ)) (g' : ℂ) t := by
  have h1 := (Complex.ofRealCLM.hasFDerivAt (x := g t)).comp_hasDerivAt t h
  simpa [Function.comp_def, Complex.ofRealCLM_apply] using h1

private lemma norm_add4_le (a b c d : ℂ) : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
  have t1 := norm_add_le (a + b + c) d
  have t2 := norm_add_le (a + b) c
  have t3 := norm_add_le a b
  linarith

private lemma integrable_norm_sq_eucl {f : EuclVec → ℂ} (hc : Continuous f)
    (hcs : HasCompactSupport f) :
    Integrable (fun x : EuclVec => ‖f x‖ ^ 2) volume :=
  (show Continuous (fun x => ‖f x‖ ^ 2) from hc.norm.pow 2).integrable_of_hasCompactSupport
    (hcs.comp_left (g := fun v : ℂ => ‖v‖ ^ 2) (by simp))

private lemma integrable_norm_sq_vec3 {V : Type*} [NormedAddCommGroup V] {f : Vec 3 → V}
    (hc : Continuous f) (hcs : HasCompactSupport f) :
    Integrable (fun x : Vec 3 => ‖f x‖ ^ 2) volume :=
  (show Continuous (fun x => ‖f x‖ ^ 2) from hc.norm.pow 2).integrable_of_hasCompactSupport
    (hcs.comp_left (g := fun v : V => ‖v‖ ^ 2) (by simp))

def toComplexE (f : Vec 3 → ℝ) (X : EuclVec) : ℂ :=
  (f (ofE3 X) : ℂ)

lemma toComplexE_contDiff {f : Vec 3 → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (toComplexE f) :=
  Complex.ofRealCLM.contDiff.comp (hf.comp ofE3.contDiff)

lemma toComplexE_hasCompactSupport {f : Vec 3 → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (toComplexE f) := by
  have h1 : HasCompactSupport (f ∘ ofE3) := hf.comp_homeomorph ofE3.toHomeomorph
  exact h1.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)

lemma pderivE_toComplexE {f : Vec 3 → ℝ} (hf : ContDiff ℝ ∞ f) (a : Fin 3) (X : EuclVec) :
    pderivE a (toComplexE f) X = ((pderiv a f (ofE3 X) : ℝ) : ℂ) := by
  have h1 : HasDerivAt (fun t : ℝ => f (ofE3 X + t • eVec a)) (pderiv a f (ofE3 X)) 0 :=
    hasDerivAt_pderiv_line (f := f) (x := ofE3 X) a (hf.differentiable (by simp) _)
  have h2 : HasDerivAt (fun t : ℝ => toComplexE f (X + t • e3 a)) (pderivE a (toComplexE f) X) 0 :=
    hasDerivAt_pderivE_line ((toComplexE_contDiff hf).differentiable (by simp) _) a
  have harg : (fun t : ℝ => toComplexE f (X + t • e3 a)) =
      fun t => ((f (ofE3 X + t • eVec a) : ℝ) : ℂ) := by
    funext t
    simp only [toComplexE, map_add, map_smul, e3, ofE3_toE3]
  rw [harg] at h2
  exact h2.unique (hasDerivAt_ofReal_comp h1)

lemma pderivE2_toComplexE {f : Vec 3 → ℝ} (hf : ContDiff ℝ ∞ f) (a b : Fin 3) (X : EuclVec) :
    pderivE b (pderivE a (toComplexE f)) X = ((pderiv b (pderiv a f) (ofE3 X) : ℝ) : ℂ) := by
  have hfun : pderivE a (toComplexE f) = toComplexE (pderiv a f) :=
    funext fun Y => pderivE_toComplexE hf a Y
  rw [hfun]
  exact pderivE_toComplexE (pderiv_contDiff a hf) b X

lemma integral_norm_sq_toComplexE (f : CcInfB ℝ) :
    ∫ X : EuclVec, ‖toComplexE f.1 X‖ ^ 2 = ‖embedL2B f‖ ^ 2 := by
  have h1 : ∫ X : EuclVec, ‖toComplexE f.1 X‖ ^ 2 = ∫ x : Vec 3, (f.1 x) ^ 2 := by
    have h := ofE3_measurePreserving.integral_comp ofE3.toHomeomorph.measurableEmbedding
      (fun x : Vec 3 => (f.1 x) ^ 2)
    rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    simp [toComplexE, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [h1, ← real_inner_self_eq_norm_sq, L2.inner_def]
  have h2 : ∫ x in unitBall, ⟪(embedL2B f : Vec 3 → ℝ) x, (embedL2B f : Vec 3 → ℝ) x⟫ =
      ∫ x in unitBall, (f.1 x) ^ 2 :=
    setIntegral_congr_ae unitBall_measurableSet
      ((ae_restrict_iff' unitBall_measurableSet).mp (embedL2B_coeFn f) |>.mono fun x hx hm => by
        rw [hx hm]; simp [sq])
  rw [h2, ← integral_indicator unitBall_measurableSet]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hm : x ∈ unitBall
  · simp [Set.indicator_of_mem hm]
  · have hz : f.1 x = 0 := image_eq_zero_of_notMem_tsupport fun h => hm (f.2.2.2 h)
    simp [Set.indicator_of_notMem hm, hz]

lemma toE3_preimage_ball_one : toE3 ⁻¹' Metric.ball (0 : EuclVec) 1 = unitBall := by
  ext x
  simp [Metric.mem_ball, dist_zero_right, norm_toE3, mem_unitBall_iff_euclNorm]

lemma ofE3_preimage_unitBall : ofE3 ⁻¹' unitBall = Metric.ball (0 : EuclVec) 1 := by
  ext X
  simp [Metric.mem_ball, dist_zero_right, mem_unitBall_iff_euclNorm, ← norm_toE3]

def invWeight (ξ : EuclVec) : ℝ :=
  ((1 + ‖ξ‖) ^ 6)⁻¹

lemma invWeight_pos (ξ : EuclVec) : 0 < invWeight ξ := by
  unfold invWeight
  positivity

lemma invWeight_continuous : Continuous invWeight :=
  ((continuous_const.add continuous_norm).pow 6).inv₀ fun ξ => (by positivity : (1 + ‖ξ‖) ^ 6 ≠ 0)

lemma invWeight_integrable : Integrable invWeight volume := by
  have h1d : Integrable (fun t : ℝ => (1 + t ^ 2)⁻¹) volume := integrable_inv_one_add_sq
  let P : Vec 3 → ℝ := fun x => (1 + (x 0) ^ 2)⁻¹ * ((1 + (x 1) ^ 2)⁻¹ * (1 + (x 2) ^ 2)⁻¹)
  have hP_triple : Integrable (fun q : ℝ × ℝ × ℝ =>
      (1 + q.1 ^ 2)⁻¹ * ((1 + q.2.1 ^ 2)⁻¹ * (1 + q.2.2 ^ 2)⁻¹))
      (volume.prod (volume.prod volume)) :=
    h1d.mul_prod (h1d.mul_prod h1d)
  have hP_vec3 : Integrable P volume := by
    have h := vec3ToTriple_measurePreserving.integrable_comp_of_integrable hP_triple
    refine h.congr (Eventually.of_forall fun x => ?_)
    change (1 + (vec3ToTriple x).1 ^ 2)⁻¹ *
        ((1 + (vec3ToTriple x).2.1 ^ 2)⁻¹ * (1 + (vec3ToTriple x).2.2 ^ 2)⁻¹) = P x
    have h0 : (vec3ToTriple x).1 = x 0 := rfl
    have h1 : (vec3ToTriple x).2.1 = x 1 := rfl
    have h2 : (vec3ToTriple x).2.2 = x 2 := rfl
    rw [h0, h1, h2]
  have hP_E : Integrable (fun ξ : EuclVec => P (ofE3 ξ)) volume :=
    ofE3_measurePreserving.integrable_comp_of_integrable hP_vec3
  refine hP_E.mono' invWeight_continuous.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (invWeight_pos ξ).le]
  have hcoord : ∀ i : Fin 3, 1 + (ξ i) ^ 2 ≤ (1 + ‖ξ‖) ^ 2 := fun i => by
    have ha : |ξ i| ≤ ‖ξ‖ := norm_apply_le_norm_euclVec ξ i
    have hsq : (ξ i) ^ 2 ≤ ‖ξ‖ ^ 2 := by
      rw [← sq_abs (ξ i)]
      exact pow_le_pow_left₀ (abs_nonneg _) ha 2
    nlinarith [norm_nonneg ξ]
  have hprod : (1 + (ξ 0) ^ 2) * ((1 + (ξ 1) ^ 2) * (1 + (ξ 2) ^ 2)) ≤ (1 + ‖ξ‖) ^ 6 := by
    have h0 := hcoord 0; have h1 := hcoord 1; have h2 := hcoord 2
    have h12 : (1 + (ξ 1) ^ 2) * (1 + (ξ 2) ^ 2) ≤ (1 + ‖ξ‖) ^ 2 * (1 + ‖ξ‖) ^ 2 :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have h012 : (1 + (ξ 0) ^ 2) * ((1 + (ξ 1) ^ 2) * (1 + (ξ 2) ^ 2)) ≤
        (1 + ‖ξ‖) ^ 2 * ((1 + ‖ξ‖) ^ 2 * (1 + ‖ξ‖) ^ 2) :=
      mul_le_mul h0 h12 (by positivity) (by positivity)
    linarith [show (1 + ‖ξ‖) ^ 2 * ((1 + ‖ξ‖) ^ 2 * (1 + ‖ξ‖) ^ 2) = (1 + ‖ξ‖) ^ 6 by ring]
  have hinv : ((1 + ‖ξ‖) ^ 6)⁻¹ ≤ ((1 + (ξ 0) ^ 2) * ((1 + (ξ 1) ^ 2) * (1 + (ξ 2) ^ 2)))⁻¹ :=
    inv_anti₀ (by positivity) hprod
  have hmul_inv : ((1 + (ξ 0) ^ 2) * ((1 + (ξ 1) ^ 2) * (1 + (ξ 2) ^ 2)))⁻¹ =
      (1 + (ξ 0) ^ 2)⁻¹ * ((1 + (ξ 1) ^ 2)⁻¹ * (1 + (ξ 2) ^ 2)⁻¹) := by
    rw [mul_inv, mul_inv]
  rw [hmul_inv] at hinv
  exact hinv

def W_inv : ℝ := ∫ ξ : EuclVec, invWeight ξ

lemma W_inv_pos : 0 < W_inv := by
  unfold W_inv
  have hpos : 0 < ∫ ξ in Metric.ball (0 : EuclVec) 1, invWeight ξ := by
    have hlo : ∀ ξ ∈ Metric.ball (0 : EuclVec) 1, (1 / 64 : ℝ) ≤ invWeight ξ := fun ξ hξ => by
      rw [Metric.mem_ball, dist_zero_right] at hξ
      unfold invWeight
      have hle : (1 + ‖ξ‖) ^ 6 ≤ 64 := by
        have h1 : 1 + ‖ξ‖ ≤ 2 := by linarith
        calc (1 + ‖ξ‖) ^ 6 ≤ (2 : ℝ) ^ 6 := pow_le_pow_left₀ (by positivity) h1 6
          _ = 64 := by norm_num
      have := inv_anti₀ (by positivity : (0 : ℝ) < (1 + ‖ξ‖) ^ 6) hle
      linarith
    have hball_pos : 0 < (volume (Metric.ball (0 : EuclVec) 1)).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne'
        (measure_ball_lt_top.ne)
    have hmono : ∫ _ξ in Metric.ball (0 : EuclVec) 1, (1 / 64 : ℝ) ≤
        ∫ ξ in Metric.ball (0 : EuclVec) 1, invWeight ξ :=
      setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
        invWeight_integrable.integrableOn measurableSet_ball hlo
    rw [setIntegral_const, Measure.real_def, smul_eq_mul] at hmono
    nlinarith
  exact lt_of_lt_of_le hpos (setIntegral_le_integral invWeight_integrable
    (Eventually.of_forall fun ξ => (invWeight_pos ξ).le))

lemma sq_norm_integral_le_invWeight {F : EuclVec → ℂ}
    (hF : Integrable F volume)
    (hF2 : Integrable (fun ξ : EuclVec => (1 + ‖ξ‖) ^ 6 * ‖F ξ‖ ^ 2) volume) :
    ‖∫ ξ : EuclVec, F ξ‖ ^ 2 ≤ W_inv * ∫ ξ : EuclVec, (1 + ‖ξ‖) ^ 6 * ‖F ξ‖ ^ 2 := by
  set A : ℝ := ∫ ξ : EuclVec, ‖F ξ‖
  set B : ℝ := ∫ ξ : EuclVec, (1 + ‖ξ‖) ^ 6 * ‖F ξ‖ ^ 2
  set t : ℝ := A / W_inv
  have hW : 0 < W_inv := W_inv_pos
  have hnonneg : 0 ≤ ∫ ξ : EuclVec,
      (t ^ 2 * invWeight ξ - 2 * t * ‖F ξ‖ + (1 + ‖ξ‖) ^ 6 * ‖F ξ‖ ^ 2) := by
    refine integral_nonneg fun ξ => ?_
    have hpos : 0 < (1 + ‖ξ‖) ^ 6 := by positivity
    have hsq : 0 ≤ (t * invWeight ξ - ‖F ξ‖) ^ 2 * (1 + ‖ξ‖) ^ 6 := by positivity
    have heq : (t * invWeight ξ - ‖F ξ‖) ^ 2 * (1 + ‖ξ‖) ^ 6 =
        t ^ 2 * invWeight ξ - 2 * t * ‖F ξ‖ + (1 + ‖ξ‖) ^ 6 * ‖F ξ‖ ^ 2 := by
      unfold invWeight
      field_simp [hpos.ne']
      ring
    rw [← heq]
    exact hsq
  have h1 : Integrable (fun ξ : EuclVec => t ^ 2 * invWeight ξ) volume :=
    invWeight_integrable.const_mul (t ^ 2)
  have h2 : Integrable (fun ξ : EuclVec => 2 * t * ‖F ξ‖) volume :=
    hF.norm.const_mul (2 * t)
  have h12 : Integrable (fun ξ : EuclVec => t ^ 2 * invWeight ξ - 2 * t * ‖F ξ‖) volume :=
    h1.sub h2
  rw [integral_add h12 hF2, integral_sub h1 h2, integral_const_mul, integral_const_mul] at hnonneg
  change 0 ≤ t ^ 2 * W_inv - 2 * t * A + B at hnonneg
  have hAB : A ^ 2 ≤ W_inv * B := by
    have hcalc : t ^ 2 * W_inv - 2 * t * A + B = B - A ^ 2 / W_inv := by
      dsimp only [t]; field_simp [hW.ne']; ring
    rw [hcalc] at hnonneg
    have hdiv : A ^ 2 / W_inv ≤ B := by linarith
    exact (div_le_iff₀ hW).mp hdiv |> fun h => by linarith
  have hnorm : ‖∫ ξ : EuclVec, F ξ‖ ≤ A := norm_integral_le_integral_norm F
  have hA0 : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
  have hsq_le : ‖∫ ξ : EuclVec, F ξ‖ ^ 2 ≤ A ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  exact hsq_le.trans hAB

lemma schwartz_exists_bound_one_add_norm_pow (φ : 𝓢(EuclVec, ℂ)) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : EuclVec, (1 + ‖ξ‖) ^ n * ‖φ ξ‖ ≤ C := by
  obtain ⟨C0, _, hC0⟩ := φ.decay 0 0
  obtain ⟨Cn, _, hCn⟩ := φ.decay n 0
  refine ⟨2 ^ n * (max C0 0 + max Cn 0), by positivity, fun ξ => ?_⟩
  have h0 : ‖φ ξ‖ ≤ max C0 0 := by
    have := hC0 ξ
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
    exact this.trans (le_max_left _ _)
  have hn : ‖ξ‖ ^ n * ‖φ ξ‖ ≤ max Cn 0 := by
    have := hCn ξ
    simp only [norm_iteratedFDeriv_zero] at this
    exact this.trans (le_max_left _ _)
  by_cases hle : ‖ξ‖ ≤ 1
  · have hp : (1 + ‖ξ‖) ^ n ≤ (2 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
    calc
      (1 + ‖ξ‖) ^ n * ‖φ ξ‖ ≤ 2 ^ n * max C0 0 := mul_le_mul hp h0 (norm_nonneg _) (by positivity)
      _ ≤ 2 ^ n * (max C0 0 + max Cn 0) := by
        gcongr; linarith [le_max_right Cn 0]
  · push Not at hle
    have hp : (1 + ‖ξ‖) ^ n ≤ (2 * ‖ξ‖) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
    calc
      (1 + ‖ξ‖) ^ n * ‖φ ξ‖ ≤ (2 * ‖ξ‖) ^ n * ‖φ ξ‖ := mul_le_mul_of_nonneg_right hp (norm_nonneg _)
      _ = 2 ^ n * (‖ξ‖ ^ n * ‖φ ξ‖) := by rw [mul_pow]; ring
      _ ≤ 2 ^ n * max Cn 0 := by gcongr
      _ ≤ 2 ^ n * (max C0 0 + max Cn 0) := by
        gcongr; linarith [le_max_right C0 0]

lemma schwartz_integrable_one_add_norm_pow_mul (φ : 𝓢(EuclVec, ℂ)) (k : ℕ) :
    Integrable (fun ξ : EuclVec => (1 + ‖ξ‖) ^ k * ‖φ ξ‖) volume := by
  obtain ⟨C, _, hC⟩ := schwartz_exists_bound_one_add_norm_pow φ (k + 6)
  refine (invWeight_integrable.const_mul C).mono' ?_ (Eventually.of_forall fun ξ => ?_)
  · exact (((continuous_const.add continuous_norm).pow k).mul φ.continuous.norm).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity)]
    have hpos : 0 < (1 + ‖ξ‖) ^ 6 := by positivity
    have h1 : (1 + ‖ξ‖) ^ k * ‖φ ξ‖ = ((1 + ‖ξ‖) ^ (k + 6) * ‖φ ξ‖) * invWeight ξ := by
      unfold invWeight; rw [pow_add]; field_simp [hpos.ne']
    rw [h1]
    exact mul_le_mul_of_nonneg_right (hC ξ) (invWeight_pos ξ).le

lemma schwartz_integrable_one_add_norm_pow_mul_sq (φ : 𝓢(EuclVec, ℂ)) (k : ℕ) :
    Integrable (fun ξ : EuclVec => (1 + ‖ξ‖) ^ k * ‖φ ξ‖ ^ 2) volume := by
  obtain ⟨C0, _, hC0⟩ := schwartz_exists_bound_one_add_norm_pow φ 0
  have hC0' : ∀ ξ : EuclVec, ‖φ ξ‖ ≤ max C0 0 := fun ξ => by
    have := hC0 ξ; simp only [pow_zero, one_mul] at this; exact this.trans (le_max_left _ _)
  refine ((schwartz_integrable_one_add_norm_pow_mul φ k).const_mul (max C0 0)).mono' ?_
    (Eventually.of_forall fun ξ => ?_)
  · exact (((continuous_const.add continuous_norm).pow k).mul (φ.continuous.norm.pow 2)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity)]
    calc
      (1 + ‖ξ‖) ^ k * ‖φ ξ‖ ^ 2 = ‖φ ξ‖ * ((1 + ‖ξ‖) ^ k * ‖φ ξ‖) := by ring
      _ ≤ max C0 0 * ((1 + ‖ξ‖) ^ k * ‖φ ξ‖) := by gcongr; exact hC0' ξ

lemma schwartz_fourierInv_eq (gS : 𝓢(EuclVec, ℂ)) (X : EuclVec) :
    gS X = ∫ ξ : EuclVec, Complex.exp (((2 * π * ⟪X, ξ⟫ : ℝ) : ℂ) * Complex.I) * (𝓕 gS ξ) := by
  have hinv : (𝓕⁻ (𝓕 gS) : 𝓢(EuclVec, ℂ)) = gS :=
    FourierTransform.fourierInv_fourier_eq (E := 𝓢(EuclVec, ℂ)) (F := 𝓢(EuclVec, ℂ)) gS
  have hinvX := congrArg (fun f : 𝓢(EuclVec, ℂ) => f X) hinv
  rw [← hinvX, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, real_inner_comm ξ X]

def angExpInt (m : ℕ) (ξ w : EuclVec) : ℂ :=
  ∫ t in Set.Ioo (0 : ℝ) 2,
    ((t ^ m : ℝ) : ℂ) * Complex.exp (((2 * π * t * ⟪w, ξ⟫ : ℝ) : ℂ) * Complex.I)

def angProfile (i k : Fin 3) (m : ℕ) (ξ w : EuclVec) : ℂ :=
  ((w i * w k : ℝ) : ℂ) * angExpInt m ξ w

lemma norm_angExpInt_le (m : ℕ) (ξ w : EuclVec) :
    ‖angExpInt m ξ w‖ ≤ (2 : ℝ) ^ (m + 1) := by
  unfold angExpInt
  calc
    ‖∫ t in Set.Ioo (0 : ℝ) 2,
        ((t ^ m : ℝ) : ℂ) * Complex.exp (((2 * π * t * ⟪w, ξ⟫ : ℝ) : ℂ) * Complex.I)‖
        ≤ ∫ t in Set.Ioo (0 : ℝ) 2,
            ‖((t ^ m : ℝ) : ℂ) * Complex.exp (((2 * π * t * ⟪w, ξ⟫ : ℝ) : ℂ) * Complex.I)‖ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ _t in Set.Ioo (0 : ℝ) 2, (2 : ℝ) ^ m := by
        refine setIntegral_mono_on ?_ (integrableOn_const (hs := measure_Ioo_lt_top.ne))
          measurableSet_Ioo fun t ht => ?_
        · have hc : Continuous (fun t : ℝ =>
              ‖((t ^ m : ℝ) : ℂ) * Complex.exp (((2 * π * t * ⟪w, ξ⟫ : ℝ) : ℂ) * Complex.I)‖) :=
            ((Complex.continuous_ofReal.comp (continuous_id.pow m)).mul
              (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
                ((continuous_const.mul continuous_id).mul continuous_const)).mul continuous_const))).norm
          exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one,
              abs_of_nonneg (pow_nonneg ht.1.le m)]
          exact pow_le_pow_left₀ ht.1.le ht.2.le m
    _ = (2 : ℝ) ^ (m + 1) := by
        rw [setIntegral_const, Measure.real_def, Real.volume_Ioo,
            ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2 - 0), smul_eq_mul]
        ring

lemma angExpInt_contDiff (m : ℕ) (ξ : EuclVec) : ContDiff ℝ ∞ (angExpInt m ξ) := by
  have hF : ContDiff ℝ ∞ (fun p : EuclVec × ℝ =>
      ((p.2 ^ m : ℝ) : ℂ) * Complex.exp (((2 * π * p.2 * ⟪p.1, ξ⟫ : ℝ) : ℂ) * Complex.I)) := by
    have hp1 : ContDiff ℝ ∞ (fun p : EuclVec × ℝ => ((p.2 ^ m : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_snd.pow m)
    have hinn : ContDiff ℝ ∞ (fun p : EuclVec × ℝ => ⟪p.1, ξ⟫) :=
      ((innerSL ℝ).flip ξ).contDiff.comp contDiff_fst
    have hphase : ContDiff ℝ ∞ (fun p : EuclVec × ℝ =>
        ((2 * π * p.2 * ⟪p.1, ξ⟫ : ℝ) : ℂ) * Complex.I) :=
      (Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul contDiff_snd).mul hinn)).mul contDiff_const
    exact hp1.mul (Complex.contDiff_exp.comp hphase)
  exact ContDiff.parametric_integral (μ := volume) isCompact_Icc Ioo_subset_Icc_self
    measure_Ioo_lt_top.ne hF

lemma angProfile_contDiff (i k : Fin 3) (m : ℕ) (ξ : EuclVec) :
    ContDiff ℝ ∞ (angProfile i k m ξ) :=
  (Complex.ofRealCLM.contDiff.comp
    ((contDiff_euclCoord_real i).mul (contDiff_euclCoord_real k))).mul (angExpInt_contDiff m ξ)

lemma angProfile_continuous_joint (i k : Fin 3) (m : ℕ) :
    Continuous (fun q : EuclVec × EuclVec => angProfile i k m q.1 q.2) := by
  have h1 : Continuous (fun q : EuclVec × EuclVec => ((q.2 i * q.2 k : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (((contDiff_euclCoord_real i).continuous.comp continuous_snd).mul
        ((contDiff_euclCoord_real k).continuous.comp continuous_snd))
  have h2 : Continuous (fun q : EuclVec × EuclVec => angExpInt m q.1 q.2) := by
    refine continuous_parametric_integral_Ioo
      (f := fun (q : EuclVec × EuclVec) (t : ℝ) =>
        ((t ^ m : ℝ) : ℂ) * Complex.exp (((2 * π * t * ⟪q.2, q.1⟫ : ℝ) : ℂ) * Complex.I)) ?_
    change Continuous (fun p : (EuclVec × EuclVec) × ℝ =>
      ((p.2 ^ m : ℝ) : ℂ) * Complex.exp (((2 * π * p.2 * ⟪p.1.2, p.1.1⟫ : ℝ) : ℂ) * Complex.I))
    exact (Complex.continuous_ofReal.comp (continuous_snd.pow m)).mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        ((continuous_const.mul continuous_snd).mul
          (continuous_inner.comp ((continuous_snd.comp continuous_fst).prodMk
            (continuous_fst.comp continuous_fst))))).mul continuous_const))
  exact h1.mul h2

lemma pderivE_angExpInt (m : ℕ) (ξ : EuclVec) (a : Fin 3) (w : EuclVec) :
    pderivE a (angExpInt m ξ) w = (((2 * π * ξ a : ℝ) : ℂ) * Complex.I) * angExpInt (m + 1) ξ w := by
  have hline : HasDerivAt (fun s : ℝ => angExpInt m ξ (w + s • e3 a))
      (pderivE a (angExpInt m ξ) w) 0 :=
    hasDerivAt_pderivE_line ((angExpInt_contDiff m ξ).differentiable (by simp) w) a
  let F : ℝ → ℝ → ℂ := fun s t =>
    ((t ^ m : ℝ) : ℂ) * Complex.exp (((2 * π * t * ⟪w + s • e3 a, ξ⟫ : ℝ) : ℂ) * Complex.I)
  let F' : ℝ → ℝ → ℂ := fun s t =>
    (((2 * π * ξ a : ℝ) : ℂ) * Complex.I) *
      (((t ^ (m + 1) : ℝ) : ℂ) * Complex.exp (((2 * π * t * ⟪w + s • e3 a, ξ⟫ : ℝ) : ℂ) * Complex.I))
  have hcont_F : ∀ s : ℝ, Continuous (F s) := fun s =>
    (Complex.continuous_ofReal.comp (continuous_id.pow m)).mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        ((continuous_const.mul continuous_id).mul continuous_const)).mul continuous_const))
  have hcont_F' : Continuous (F' 0) :=
    continuous_const.mul ((Complex.continuous_ofReal.comp (continuous_id.pow (m + 1))).mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        ((continuous_const.mul continuous_id).mul continuous_const)).mul continuous_const)))
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 2, ∀ s ∈ Metric.ball (0 : ℝ) 1,
      HasDerivAt (fun u => F u t) (F' s t) s := fun t _ s _ => by
    have harg : (fun u : ℝ => ((2 * π * t * ⟪w + u • e3 a, ξ⟫ : ℝ) : ℂ) * Complex.I) =
        fun u : ℝ => (u : ℂ) * (((2 * π * t * ξ a : ℝ) : ℂ) * Complex.I) +
          (((2 * π * t * ⟪w, ξ⟫ : ℝ) : ℂ) * Complex.I) := by
      funext u
      rw [inner_add_left, inner_smul_left, conj_trivial, real_inner_comm ξ (e3 a), inner_e3_right]
      push_cast; ring
    have hlin : HasDerivAt (fun u : ℝ => ((2 * π * t * ⟪w + u • e3 a, ξ⟫ : ℝ) : ℂ) * Complex.I)
        (((2 * π * t * ξ a : ℝ) : ℂ) * Complex.I) s := by
      rw [harg]
      have h := ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const
        (((2 * π * t * ξ a : ℝ) : ℂ) * Complex.I)).add_const
        (((2 * π * t * ⟪w, ξ⟫ : ℝ) : ℂ) * Complex.I)
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] at h
      exact h
    have hexp := hlin.cexp.const_mul ((t ^ m : ℝ) : ℂ)
    convert hexp using 1
    dsimp only [F']
    rw [pow_succ]
    push_cast; ring
  have hbound : ∀ t ∈ Set.Ioo (0 : ℝ) 2, ∀ s ∈ Metric.ball (0 : ℝ) 1,
      ‖F' s t‖ ≤ (2 * π * |ξ a|) * (2 : ℝ) ^ (m + 1) := fun t ht s _ => by
    dsimp only [F']
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, Complex.norm_I, Complex.norm_exp_ofReal_mul_I,
        mul_one, mul_one, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π),
        abs_of_nonneg (pow_nonneg ht.1.le (m + 1))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2.le (m + 1)) (by positivity)
  have hd_int := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioo (0 : ℝ) 2))
    (F := F) (F' := F') (x₀ := (0 : ℝ)) (s := Metric.ball (0 : ℝ) 1)
    (bound := fun _ => (2 * π * |ξ a|) * (2 : ℝ) ^ (m + 1))
    (Metric.ball_mem_nhds 0 one_pos)
    (Eventually.of_forall fun s => (hcont_F s).aestronglyMeasurable)
    (((hcont_F 0).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)
    hcont_F'.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioo hbound)
    (integrableOn_const (hs := measure_Ioo_lt_top.ne))
    (ae_restrict_of_forall_mem measurableSet_Ioo hderiv)
  have heq : pderivE a (angExpInt m ξ) w = ∫ t in Set.Ioo (0 : ℝ) 2, F' 0 t :=
    hline.unique hd_int.2
  rw [heq]
  simp only [F', zero_smul, add_zero, integral_const_mul]
  rfl

lemma pderivE_angProfile (i k : Fin 3) (m : ℕ) (ξ : EuclVec) (a : Fin 3) (w : EuclVec) :
    pderivE a (angProfile i k m ξ) w =
      (((if i = a then w k else 0) + (if k = a then w i else 0) : ℝ) : ℂ) * angExpInt m ξ w +
      ((w i * w k : ℝ) : ℂ) * ((((2 * π * ξ a : ℝ) : ℂ) * Complex.I) * angExpInt (m + 1) ξ w) := by
  have h1 : HasDerivAt (fun s : ℝ => angProfile i k m ξ (w + s • e3 a))
      (pderivE a (angProfile i k m ξ) w) 0 :=
    hasDerivAt_pderivE_line ((angProfile_contDiff i k m ξ).differentiable (by simp) w) a
  have hpoly : HasDerivAt (fun s : ℝ => (((w + s • e3 a) i * (w + s • e3 a) k : ℝ) : ℂ))
      ((((if i = a then w k else 0) + (if k = a then w i else 0) : ℝ) : ℂ)) 0 := by
    have hcoord : ∀ c : Fin 3, HasDerivAt (fun s : ℝ => (w + s • e3 a) c) (if c = a then 1 else 0) 0 := by
      intro c
      have harg : (fun s : ℝ => (w + s • e3 a) c) = fun s => w c + s * (if c = a then (1 : ℝ) else 0) := by
        funext s; simp [e3, eVec, Pi.single_apply, eq_comm]
      rw [harg]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (if c = a then (1 : ℝ) else 0)).const_add (w c)
    have hmul := (hcoord i).mul (hcoord k)
    have hr : (if i = a then (1 : ℝ) else 0) * (w + (0 : ℝ) • e3 a) k +
        (w + (0 : ℝ) • e3 a) i * (if k = a then 1 else 0) =
        (if i = a then w k else 0) + (if k = a then w i else 0) := by
      simp only [zero_smul, add_zero]; split_ifs <;> ring
    rw [hr] at hmul
    exact hasDerivAt_ofReal_comp hmul
  have hexp : HasDerivAt (fun s : ℝ => angExpInt m ξ (w + s • e3 a))
      ((((2 * π * ξ a : ℝ) : ℂ) * Complex.I) * angExpInt (m + 1) ξ w) 0 := by
    rw [← pderivE_angExpInt m ξ a w]
    exact hasDerivAt_pderivE_line ((angExpInt_contDiff m ξ).differentiable (by simp) w) a
  have hprod := hpoly.mul hexp
  simpa [angProfile] using h1.unique hprod

lemma pderivE2_angProfile (i k : Fin 3) (m : ℕ) (ξ : EuclVec) (a b : Fin 3) (w : EuclVec) :
    pderivE b (pderivE a (angProfile i k m ξ)) w =
      (((if i = a ∧ k = b then (1 : ℝ) else 0) + (if k = a ∧ i = b then (1 : ℝ) else 0) : ℝ) : ℂ) *
        angExpInt m ξ w +
      (((if i = a then w k else 0) + (if k = a then w i else 0) : ℝ) : ℂ) *
        ((((2 * π * ξ b : ℝ) : ℂ) * Complex.I) * angExpInt (m + 1) ξ w) +
      (((if i = b then w k else 0) + (if k = b then w i else 0) : ℝ) : ℂ) *
        ((((2 * π * ξ a : ℝ) : ℂ) * Complex.I) * angExpInt (m + 1) ξ w) +
      ((w i * w k : ℝ) : ℂ) *
        ((((2 * π * ξ a : ℝ) : ℂ) * Complex.I) *
          ((((2 * π * ξ b : ℝ) : ℂ) * Complex.I) * angExpInt (m + 2) ξ w)) := by
  have h1 : HasDerivAt (fun s : ℝ => pderivE a (angProfile i k m ξ) (w + s • e3 b))
      (pderivE b (pderivE a (angProfile i k m ξ)) w) 0 :=
    hasDerivAt_pderivE_line ((contDiff_pderivE a (angProfile_contDiff i k m ξ)).differentiable (by simp) w) b
  have hfun : (fun s : ℝ => pderivE a (angProfile i k m ξ) (w + s • e3 b)) = fun s =>
      (((if i = a then (w + s • e3 b) k else 0) + (if k = a then (w + s • e3 b) i else 0) : ℝ) : ℂ) *
        angExpInt m ξ (w + s • e3 b) +
      ((((w + s • e3 b) i * (w + s • e3 b) k : ℝ) : ℂ) *
        ((((2 * π * ξ a : ℝ) : ℂ) * Complex.I) * angExpInt (m + 1) ξ (w + s • e3 b))) :=
    funext fun s => pderivE_angProfile i k m ξ a (w + s • e3 b)
  rw [hfun] at h1
  have hcoord : ∀ c : Fin 3, HasDerivAt (fun s : ℝ => (w + s • e3 b) c) (if c = b then 1 else 0) 0 := by
    intro c
    have harg : (fun s : ℝ => (w + s • e3 b) c) = fun s => w c + s * (if c = b then (1 : ℝ) else 0) := by
      funext s; simp [e3, eVec, Pi.single_apply, eq_comm]
    rw [harg]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (if c = b then (1 : ℝ) else 0)).const_add (w c)
  have hlin1 : HasDerivAt
      (fun s : ℝ => (((if i = a then (w + s • e3 b) k else 0) +
        (if k = a then (w + s • e3 b) i else 0) : ℝ) : ℂ))
      ((((if i = a ∧ k = b then (1 : ℝ) else 0) + (if k = a ∧ i = b then (1 : ℝ) else 0) : ℝ) : ℂ)) 0 := by
    have ht1 : HasDerivAt (fun s : ℝ => if i = a then (w + s • e3 b) k else 0)
        (if i = a ∧ k = b then (1 : ℝ) else 0) 0 := by
      by_cases hia : i = a
      · simpa [hia] using hcoord k
      · simpa [hia] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    have ht2 : HasDerivAt (fun s : ℝ => if k = a then (w + s • e3 b) i else 0)
        (if k = a ∧ i = b then (1 : ℝ) else 0) 0 := by
      by_cases hka : k = a
      · simpa [hka] using hcoord i
      · simpa [hka] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    exact hasDerivAt_ofReal_comp (ht1.add ht2)
  have hexp0 : HasDerivAt (fun s : ℝ => angExpInt m ξ (w + s • e3 b))
      ((((2 * π * ξ b : ℝ) : ℂ) * Complex.I) * angExpInt (m + 1) ξ w) 0 := by
    rw [← pderivE_angExpInt m ξ b w]
    exact hasDerivAt_pderivE_line ((angExpInt_contDiff m ξ).differentiable (by simp) w) b
  have hexp1 : HasDerivAt (fun s : ℝ => angExpInt (m + 1) ξ (w + s • e3 b))
      ((((2 * π * ξ b : ℝ) : ℂ) * Complex.I) * angExpInt (m + 2) ξ w) 0 := by
    rw [← pderivE_angExpInt (m + 1) ξ b w]
    exact hasDerivAt_pderivE_line ((angExpInt_contDiff (m + 1) ξ).differentiable (by simp) w) b
  have hpoly : HasDerivAt (fun s : ℝ => (((w + s • e3 b) i * (w + s • e3 b) k : ℝ) : ℂ))
      ((((if i = b then w k else 0) + (if k = b then w i else 0) : ℝ) : ℂ)) 0 := by
    have hmul := (hcoord i).mul (hcoord k)
    have hr : (if i = b then (1 : ℝ) else 0) * (w + (0 : ℝ) • e3 b) k +
        (w + (0 : ℝ) • e3 b) i * (if k = b then 1 else 0) =
        (if i = b then w k else 0) + (if k = b then w i else 0) := by
      simp only [zero_smul, add_zero]; split_ifs <;> ring
    rw [hr] at hmul
    exact hasDerivAt_ofReal_comp hmul
  have hd_sum := (hlin1.mul hexp0).add (hpoly.mul (hexp1.const_mul (((2 * π * ξ a : ℝ) : ℂ) * Complex.I)))
  have heq := h1.unique hd_sum
  simpa only [zero_smul, add_zero, add_assoc] using heq

lemma norm_angProfile_le (i k : Fin 3) (m : ℕ) (ξ w : EuclVec) (hw : ‖w‖ = 1) :
    ‖angProfile i k m ξ w‖ ≤ (2 : ℝ) ^ (m + 1) := by
  unfold angProfile
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  have hi : |w i| ≤ 1 := by rw [← hw]; exact norm_apply_le_norm_euclVec w i
  have hk : |w k| ≤ 1 := by rw [← hw]; exact norm_apply_le_norm_euclVec w k
  have hik : |w i| * |w k| ≤ 1 := by nlinarith [abs_nonneg (w i), abs_nonneg (w k)]
  calc
    |w i| * |w k| * ‖angExpInt m ξ w‖ ≤ 1 * (2 : ℝ) ^ (m + 1) :=
      mul_le_mul hik (norm_angExpInt_le m ξ w) (norm_nonneg _) (by positivity)
    _ = (2 : ℝ) ^ (m + 1) := one_mul _

lemma norm_pderivE_angProfile_le (i k : Fin 3) (m : ℕ) (ξ : EuclVec) (a : Fin 3)
    (w : EuclVec) (hw : ‖w‖ = 1) :
    ‖pderivE a (angProfile i k m ξ) w‖ ≤ (2 : ℝ) ^ (m + 3) * (1 + π) * (1 + ‖ξ‖) := by
  rw [pderivE_angProfile]
  have hi : |w i| ≤ 1 := by rw [← hw]; exact norm_apply_le_norm_euclVec w i
  have hk : |w k| ≤ 1 := by rw [← hw]; exact norm_apply_le_norm_euclVec w k
  have hξ : |ξ a| ≤ ‖ξ‖ := norm_apply_le_norm_euclVec ξ a
  have h1 : ‖(((if i = a then w k else 0) + (if k = a then w i else 0) : ℝ) : ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have ht1 : |if i = a then w k else 0| ≤ 1 := by split_ifs <;> simp [hk]
    have ht2 : |if k = a then w i else 0| ≤ 1 := by split_ifs <;> simp [hi]
    linarith [abs_add_le (if i = a then w k else 0) (if k = a then w i else 0)]
  have h2 : ‖((w i * w k : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    nlinarith [abs_nonneg (w i), abs_nonneg (w k)]
  have h3 : ‖(((2 * π * ξ a : ℝ) : ℂ) * Complex.I)‖ ≤ 2 * π * ‖ξ‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
        abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    gcongr
  have htri := norm_add_le
    ((((if i = a then w k else 0) + (if k = a then w i else 0) : ℝ) : ℂ) * angExpInt m ξ w)
    (((w i * w k : ℝ) : ℂ) * ((((2 * π * ξ a : ℝ) : ℂ) * Complex.I) * angExpInt (m + 1) ξ w))
  have htA : ‖(((if i = a then w k else 0) + (if k = a then w i else 0) : ℝ) : ℂ) * angExpInt m ξ w‖ ≤
      2 * (2 : ℝ) ^ (m + 1) := by
    rw [norm_mul]; exact mul_le_mul h1 (norm_angExpInt_le m ξ w) (norm_nonneg _) (by positivity)
  have htB : ‖((w i * w k : ℝ) : ℂ) * ((((2 * π * ξ a : ℝ) : ℂ) * Complex.I) * angExpInt (m + 1) ξ w)‖ ≤
      2 * π * ‖ξ‖ * (2 : ℝ) ^ (m + 2) := by
    rw [norm_mul, norm_mul]
    have hinner := mul_le_mul h3 (norm_angExpInt_le (m + 1) ξ w) (norm_nonneg _) (by positivity)
    calc
      ‖((w i * w k : ℝ) : ℂ)‖ * (‖(((2 * π * ξ a : ℝ) : ℂ) * Complex.I)‖ * ‖angExpInt (m + 1) ξ w‖)
          ≤ 1 * (2 * π * ‖ξ‖ * (2 : ℝ) ^ (m + 2)) :=
            mul_le_mul h2 hinner (by positivity) (by positivity)
      _ = 2 * π * ‖ξ‖ * (2 : ℝ) ^ (m + 2) := one_mul _
  have h2pow : (2 : ℝ) ^ (m + 1) > 0 := by positivity
  have hpow2 : (2 : ℝ) ^ (m + 2) = 2 * (2 : ℝ) ^ (m + 1) := by ring
  have hpow3 : (2 : ℝ) ^ (m + 3) = 4 * (2 : ℝ) ^ (m + 1) := by ring
  rw [hpow2] at htB
  rw [hpow3]
  nlinarith [Real.pi_pos, norm_nonneg ξ]

lemma norm_pderivE2_angProfile_le (i k : Fin 3) (m : ℕ) (ξ : EuclVec) (a b : Fin 3)
    (w : EuclVec) (hw : ‖w‖ = 1) :
    ‖pderivE b (pderivE a (angProfile i k m ξ)) w‖ ≤
      (2 : ℝ) ^ (m + 3) * (1 + 2 * π) ^ 2 * (1 + ‖ξ‖) ^ 2 := by
  rw [pderivE2_angProfile]
  have hi : |w i| ≤ 1 := by rw [← hw]; exact norm_apply_le_norm_euclVec w i
  have hk : |w k| ≤ 1 := by rw [← hw]; exact norm_apply_le_norm_euclVec w k
  have hξa : |ξ a| ≤ ‖ξ‖ := norm_apply_le_norm_euclVec ξ a
  have hξb : |ξ b| ≤ ‖ξ‖ := norm_apply_le_norm_euclVec ξ b
  have hcoef0 : ‖(((if i = a ∧ k = b then (1 : ℝ) else 0) +
      (if k = a ∧ i = b then (1 : ℝ) else 0) : ℝ) : ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have t1 : |if i = a ∧ k = b then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
    have t2 : |if k = a ∧ i = b then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
    linarith [abs_add_le (if i = a ∧ k = b then (1 : ℝ) else 0) (if k = a ∧ i = b then (1 : ℝ) else 0)]
  have hcoef1 : ∀ c : Fin 3,
      ‖(((if i = c then w k else 0) + (if k = c then w i else 0) : ℝ) : ℂ)‖ ≤ 2 := fun c => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have t1 : |if i = c then w k else 0| ≤ 1 := by split_ifs <;> simp [hk]
    have t2 : |if k = c then w i else 0| ≤ 1 := by split_ifs <;> simp [hi]
    linarith [abs_add_le (if i = c then w k else 0) (if k = c then w i else 0)]
  have hcoef2 : ‖((w i * w k : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    nlinarith [abs_nonneg (w i), abs_nonneg (w k)]
  have hξ_norm : ∀ c : Fin 3, ‖(((2 * π * ξ c : ℝ) : ℂ) * Complex.I)‖ ≤ 2 * π * ‖ξ‖ := fun c => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
        abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    gcongr; exact norm_apply_le_norm_euclVec ξ c
  have ht1 : ‖(((if i = a ∧ k = b then (1 : ℝ) else 0) +
      (if k = a ∧ i = b then (1 : ℝ) else 0) : ℝ) : ℂ) * angExpInt m ξ w‖ ≤ 2 * (2 : ℝ) ^ (m + 1) := by
    rw [norm_mul]; exact mul_le_mul hcoef0 (norm_angExpInt_le m ξ w) (norm_nonneg _) (by positivity)
  have ht2 : ‖(((if i = a then w k else 0) + (if k = a then w i else 0) : ℝ) : ℂ) *
      ((((2 * π * ξ b : ℝ) : ℂ) * Complex.I) * angExpInt (m + 1) ξ w)‖ ≤
      2 * (2 * π * ‖ξ‖ * (2 : ℝ) ^ (m + 2)) := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul (hcoef1 a)
      (mul_le_mul (hξ_norm b) (norm_angExpInt_le (m + 1) ξ w) (norm_nonneg _) (by positivity))
      (by positivity) (by positivity)
  have ht3 : ‖(((if i = b then w k else 0) + (if k = b then w i else 0) : ℝ) : ℂ) *
      ((((2 * π * ξ a : ℝ) : ℂ) * Complex.I) * angExpInt (m + 1) ξ w)‖ ≤
      2 * (2 * π * ‖ξ‖ * (2 : ℝ) ^ (m + 2)) := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul (hcoef1 b)
      (mul_le_mul (hξ_norm a) (norm_angExpInt_le (m + 1) ξ w) (norm_nonneg _) (by positivity))
      (by positivity) (by positivity)
  have ht4 : ‖((w i * w k : ℝ) : ℂ) *
      ((((2 * π * ξ a : ℝ) : ℂ) * Complex.I) *
        ((((2 * π * ξ b : ℝ) : ℂ) * Complex.I) * angExpInt (m + 2) ξ w))‖ ≤
      (2 * π * ‖ξ‖) * (2 * π * ‖ξ‖ * (2 : ℝ) ^ (m + 3)) := by
    rw [norm_mul, norm_mul, norm_mul]
    have hinner1 := mul_le_mul (hξ_norm b) (norm_angExpInt_le (m + 2) ξ w) (norm_nonneg _) (by positivity)
    have hinner2 := mul_le_mul (hξ_norm a) hinner1 (by positivity) (by positivity)
    have houter := mul_le_mul hcoef2 hinner2 (by positivity) (by positivity)
    simpa [one_mul] using houter
  have hsum : ‖(((if i = a ∧ k = b then (1 : ℝ) else 0) + (if k = a ∧ i = b then (1 : ℝ) else 0) : ℝ) : ℂ) *
        angExpInt m ξ w +
      (((if i = a then w k else 0) + (if k = a then w i else 0) : ℝ) : ℂ) *
        ((((2 * π * ξ b : ℝ) : ℂ) * Complex.I) * angExpInt (m + 1) ξ w) +
      (((if i = b then w k else 0) + (if k = b then w i else 0) : ℝ) : ℂ) *
        ((((2 * π * ξ a : ℝ) : ℂ) * Complex.I) * angExpInt (m + 1) ξ w) +
      ((w i * w k : ℝ) : ℂ) *
        ((((2 * π * ξ a : ℝ) : ℂ) * Complex.I) *
          ((((2 * π * ξ b : ℝ) : ℂ) * Complex.I) * angExpInt (m + 2) ξ w))‖ ≤
      2 * (2 : ℝ) ^ (m + 1) + 2 * (2 * π * ‖ξ‖ * (2 : ℝ) ^ (m + 2)) +
        2 * (2 * π * ‖ξ‖ * (2 : ℝ) ^ (m + 2)) +
        (2 * π * ‖ξ‖) * (2 * π * ‖ξ‖ * (2 : ℝ) ^ (m + 3)) := by
    have h4 := norm_add4_le
      ((((if i = a ∧ k = b then (1 : ℝ) else 0) + (if k = a ∧ i = b then (1 : ℝ) else 0) : ℝ) : ℂ) *
        angExpInt m ξ w)
      ((((if i = a then w k else 0) + (if k = a then w i else 0) : ℝ) : ℂ) *
        ((((2 * π * ξ b : ℝ) : ℂ) * Complex.I) * angExpInt (m + 1) ξ w))
      ((((if i = b then w k else 0) + (if k = b then w i else 0) : ℝ) : ℂ) *
        ((((2 * π * ξ a : ℝ) : ℂ) * Complex.I) * angExpInt (m + 1) ξ w))
      (((w i * w k : ℝ) : ℂ) *
        ((((2 * π * ξ a : ℝ) : ℂ) * Complex.I) *
          ((((2 * π * ξ b : ℝ) : ℂ) * Complex.I) * angExpInt (m + 2) ξ w)))
    linarith
  refine hsum.trans ?_
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
  have hp2 : (2 : ℝ) ^ (m + 2) = 2 * (2 : ℝ) ^ (m + 1) := by ring
  have hp3 : (2 : ℝ) ^ (m + 3) = 4 * (2 : ℝ) ^ (m + 1) := by ring
  rw [hp2, hp3]
  have hpoly : 2 + 16 * π * ‖ξ‖ + 16 * π ^ 2 * ‖ξ‖ ^ 2 ≤
      4 * (1 + 2 * π) ^ 2 * (1 + ‖ξ‖) ^ 2 := by
    nlinarith [Real.pi_pos, norm_nonneg ξ, sq_nonneg π, sq_nonneg ‖ξ‖]
  nlinarith

def C_ang1 (m : ℕ) : ℝ :=
  C_K_ord1 * ((2 : ℝ) ^ (m + 1) + (2 : ℝ) ^ (m + 3) * (1 + π))

lemma C_ang1_pos (m : ℕ) : 0 < C_ang1 m := by
  unfold C_ang1; have := C_K_ord1_pos; positivity

def C_ang2 (m : ℕ) : ℝ :=
  C_Kp * ((2 : ℝ) ^ (m + 1) + (2 : ℝ) ^ (m + 3) * (1 + π) + (2 : ℝ) ^ (m + 3) * (1 + 2 * π) ^ 2)

lemma C_ang2_pos (m : ℕ) : 0 < C_ang2 m := by
  unfold C_ang2; have := C_Kp_pos; positivity

lemma norm_fourier_radKernel_angProfile_ord1 {p : ℕ} (hp : p ≤ 3)
    (i k : Fin 3) (m : ℕ) (ξ ζ : EuclVec) :
    (1 + ‖ζ‖) * ‖𝓕 (radKernel p (angProfile i k m ξ)) ζ‖ ≤ C_ang1 m * (1 + ‖ξ‖) := by
  have h := norm_fourier_radKernel_ord1_le hp (angProfile_contDiff i k m ξ)
    (M0 := (2 : ℝ) ^ (m + 1) * (1 + ‖ξ‖))
    (M1 := (2 : ℝ) ^ (m + 3) * (1 + π) * (1 + ‖ξ‖))
    (by positivity) (by positivity)
    (fun w hw => (norm_angProfile_le i k m ξ w hw).trans (by
      have : (1 : ℝ) ≤ 1 + ‖ξ‖ := by linarith [norm_nonneg ξ]
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (m + 1) by positivity]))
    (fun a w hw => norm_pderivE_angProfile_le i k m ξ a w hw)
    ζ
  refine h.trans (le_of_eq ?_)
  unfold C_ang1; ring

lemma norm_fourier_radKernel_angProfile_ord2 {p : ℕ} (hp1 : 1 ≤ p) (hp3 : p ≤ 3)
    (i k : Fin 3) (m : ℕ) (ξ ζ : EuclVec) :
    (1 + ‖ζ‖) ^ 2 * ‖𝓕 (radKernel p (angProfile i k m ξ)) ζ‖ ≤ C_ang2 m * (1 + ‖ξ‖) ^ 2 := by
  have h1le : (1 : ℝ) ≤ 1 + ‖ξ‖ := by linarith [norm_nonneg ξ]
  have h1sq : (1 : ℝ) ≤ (1 + ‖ξ‖) ^ 2 := by nlinarith
  have h1lin : 1 + ‖ξ‖ ≤ (1 + ‖ξ‖) ^ 2 := by nlinarith
  have h := norm_fourier_radKernel_pos_le hp1 hp3 (angProfile_contDiff i k m ξ)
    (M0 := (2 : ℝ) ^ (m + 1) * (1 + ‖ξ‖) ^ 2)
    (M1 := (2 : ℝ) ^ (m + 3) * (1 + π) * (1 + ‖ξ‖) ^ 2)
    (M2 := (2 : ℝ) ^ (m + 3) * (1 + 2 * π) ^ 2 * (1 + ‖ξ‖) ^ 2)
    (by positivity) (by positivity) (by positivity)
    (fun w hw => (norm_angProfile_le i k m ξ w hw).trans (by
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (m + 1) by positivity]))
    (fun a w hw => (norm_pderivE_angProfile_le i k m ξ a w hw).trans (by
      have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (m + 3) * (1 + π) := by positivity
      exact mul_le_mul_of_nonneg_left h1lin hpos))
    (fun a b w hw => norm_pderivE2_angProfile_le i k m ξ b a w hw)
    ζ
  refine h.trans (le_of_eq ?_)
  unfold C_ang2; ring

def sliceOp (g : Vec 3 → ℝ) (i k : Fin 3) (p m : ℕ) (f : Vec 3 → ℝ) (x : Vec 3) : ℝ :=
  ∫ q in bogBox,
    (q 0) ^ p * Real.sin (q 1) * sphDir (q 1) (q 2) i * sphDir (q 1) (q 2) k * (q 3) ^ m *
      g (x + q 3 • sphDir (q 1) (q 2)) * f (x - q 0 • sphDir (q 1) (q 2))

lemma sliceOp_integrand_contDiff {g f : Vec 3 → ℝ} (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f)
    (i k : Fin 3) (p m : ℕ) :
    ContDiff ℝ ∞ (fun z : Vec 3 × Vec 4 =>
      (z.2 0) ^ p * Real.sin (z.2 1) * sphDir (z.2 1) (z.2 2) i * sphDir (z.2 1) (z.2 2) k *
        (z.2 3) ^ m * g (z.1 + z.2 3 • sphDir (z.2 1) (z.2 2)) *
        f (z.1 - z.2 0 • sphDir (z.2 1) (z.2 2))) := by
  have hr : ContDiff ℝ ∞ (fun z : Vec 3 × Vec 4 => z.2 0) :=
    (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 0).comp contDiff_snd
  have hθ : ContDiff ℝ ∞ (fun z : Vec 3 × Vec 4 => z.2 1) :=
    (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 1).comp contDiff_snd
  have hφ : ContDiff ℝ ∞ (fun z : Vec 3 × Vec 4 => z.2 2) :=
    (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 2).comp contDiff_snd
  have ht : ContDiff ℝ ∞ (fun z : Vec 3 × Vec 4 => z.2 3) :=
    (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 3).comp contDiff_snd
  have hω : ContDiff ℝ ∞ (fun z : Vec 3 × Vec 4 => sphDir (z.2 1) (z.2 2)) :=
    sphDir_contDiff.comp (hθ.prodMk hφ)
  have hωi : ContDiff ℝ ∞ (fun z : Vec 3 × Vec 4 => sphDir (z.2 1) (z.2 2) i) :=
    (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i).comp hω
  have hωk : ContDiff ℝ ∞ (fun z : Vec 3 × Vec 4 => sphDir (z.2 1) (z.2 2) k) :=
    (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) k).comp hω
  exact ((((((hr.pow p).mul (Real.contDiff_sin.comp hθ)).mul hωi).mul hωk).mul (ht.pow m)).mul
    (hg.comp (contDiff_fst.add (ht.smul hω)))).mul (hf.comp (contDiff_fst.sub (hr.smul hω)))

lemma sliceOp_contDiff {g f : Vec 3 → ℝ} (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f)
    (i k : Fin 3) (p m : ℕ) : ContDiff ℝ ∞ (sliceOp g i k p m f) :=
  ContDiff.parametric_integral bogBoxCompact_isCompact bogBox_subset_compact bogBox_volume_ne_top
    (sliceOp_integrand_contDiff hg hf i k p m)

def sliceTerm (gS : 𝓢(EuclVec, ℂ)) (i k : Fin 3) (p m : ℕ) (fℂ : EuclVec → ℂ)
    (ξ X : EuclVec) : ℂ :=
  (𝓕 gS ξ) * Complex.exp (((2 * π * ⟪X, ξ⟫ : ℝ) : ℂ) * Complex.I) *
    (radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] fℂ) X

def sliceTermD1 (gS : 𝓢(EuclVec, ℂ)) (i k : Fin 3) (p m : ℕ) (fℂ : EuclVec → ℂ)
    (a : Fin 3) (ξ X : EuclVec) : ℂ :=
  (𝓕 gS ξ) * Complex.exp (((2 * π * ⟪X, ξ⟫ : ℝ) : ℂ) * Complex.I) *
    ((((2 * π * ξ a : ℝ) : ℂ) * Complex.I) *
        (radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] fℂ) X +
      (radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] pderivE a fℂ) X)

def sliceTermD2 (gS : 𝓢(EuclVec, ℂ)) (i k : Fin 3) (p m : ℕ) (fℂ : EuclVec → ℂ)
    (a b : Fin 3) (ξ X : EuclVec) : ℂ :=
  (𝓕 gS ξ) * Complex.exp (((2 * π * ⟪X, ξ⟫ : ℝ) : ℂ) * Complex.I) *
    (((((2 * π * ξ b : ℝ) : ℂ) * Complex.I) * (((2 * π * ξ a : ℝ) : ℂ) * Complex.I)) *
        (radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] fℂ) X +
      (((2 * π * ξ a : ℝ) : ℂ) * Complex.I) *
        (radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] pderivE b fℂ) X +
      (((2 * π * ξ b : ℝ) : ℂ) * Complex.I) *
        (radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] pderivE a fℂ) X +
      (radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume]
        pderivE b (pderivE a fℂ)) X)

lemma norm_conv_angProfile_le (p m : ℕ) (i k : Fin 3) {h : EuclVec → ℂ}
    {Mh : ℝ} (hMh : 0 ≤ Mh) (hh : ∀ X : EuclVec, ‖h X‖ ≤ Mh) (ξ X : EuclVec) :
    ‖(radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] h) X‖ ≤
      (12 * π * (3 : ℝ) ^ p * (2 : ℝ) ^ (m + 1)) * Mh := by
  unfold MeasureTheory.convolution
  simp only [ContinuousLinearMap.mul_apply']
  have hK_int := radKernel_integrable p (angProfile_contDiff i k m ξ).continuous
  calc
    ‖∫ z : EuclVec, radKernel p (angProfile i k m ξ) z * h (X - z)‖
        ≤ ∫ z : EuclVec, ‖radKernel p (angProfile i k m ξ) z * h (X - z)‖ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ z : EuclVec, ‖radKernel p (angProfile i k m ξ) z‖ * Mh := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          (hK_int.norm.mul_const Mh) (Eventually.of_forall fun z => ?_)
        dsimp only
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hh (X - z)) (norm_nonneg _)
    _ = (∫ z : EuclVec, ‖radKernel p (angProfile i k m ξ) z‖) * Mh := integral_mul_const _ _
    _ ≤ (12 * π * (3 : ℝ) ^ p * (2 : ℝ) ^ (m + 1)) * Mh := by
        gcongr
        exact integral_norm_radKernel_le p (angProfile_contDiff i k m ξ).continuous
          (by positivity) (fun w hw => norm_angProfile_le i k m ξ w hw)

lemma continuous_conv_angProfile (p m : ℕ) (i k : Fin 3) {h : EuclVec → ℂ}
    (hh_cont : Continuous h) (hh_cs : HasCompactSupport h) :
    Continuous (fun q : EuclVec × EuclVec =>
      (radKernel p (angProfile i k m q.2) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] h) q.1) := by
  obtain ⟨Mh, hMh⟩ := hh_cs.exists_bound_of_continuous hh_cont
  have hMh0 : 0 ≤ Mh := (norm_nonneg (h 0)).trans (hMh 0)
  let bound : EuclVec → ℝ := fun z =>
    ‖radKernel p (fun _ => (((2 : ℝ) ^ (m + 1) : ℝ) : ℂ)) z‖ * Mh
  have hbound_int : Integrable bound volume :=
    (radKernel_integrable p continuous_const).norm.mul_const Mh
  refine MeasureTheory.continuous_of_dominated
    (F := fun (q : EuclVec × EuclVec) (z : EuclVec) =>
      radKernel p (angProfile i k m q.2) z * h (q.1 - z))
    (bound := bound) ?_ ?_ hbound_int ?_
  · intro q
    exact ((radKernel_integrable p (angProfile_contDiff i k m q.2).continuous).aestronglyMeasurable).mul
      (hh_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · intro q
    refine Eventually.of_forall fun z => ?_
    rw [norm_mul]
    have hK_le : ‖radKernel p (angProfile i k m q.2) z‖ ≤
        ‖radKernel p (fun _ => (((2 : ℝ) ^ (m + 1) : ℝ) : ℂ)) z‖ := by
      unfold radKernel
      split_ifs with h0
      · simp
      · rw [norm_mul, norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        dsimp only
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hu : ‖‖z‖⁻¹ • z‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
              inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
        exact norm_angProfile_le i k m q.2 (‖z‖⁻¹ • z) hu
    exact mul_le_mul hK_le (hMh (q.1 - z)) (norm_nonneg _) (norm_nonneg _)
  · have hne0 : ∀ᵐ z : EuclVec, z ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [hne0] with z hz
    have hK_cont : Continuous (fun q : EuclVec × EuclVec => radKernel p (angProfile i k m q.2) z) := by
      have heq : (fun q : EuclVec × EuclVec => radKernel p (angProfile i k m q.2) z) =
          fun q => ((chi ‖z‖ * (‖z‖ : ℝ) ^ ((p : ℤ) - 2) : ℝ) : ℂ) *
            angProfile i k m q.2 (‖z‖⁻¹ • z) :=
        funext fun q => by simp [radKernel, hz]
      rw [heq]
      exact continuous_const.mul
        ((angProfile_continuous_joint i k m).comp (continuous_snd.prodMk continuous_const))
    exact hK_cont.mul (hh_cont.comp (continuous_fst.sub continuous_const))

private lemma continuous_conv_angProfile_snd (p m : ℕ) (i k : Fin 3) {h : EuclVec → ℂ}
    (hh_cont : Continuous h) (hh_cs : HasCompactSupport h) (X : EuclVec) :
    Continuous (fun ξ : EuclVec =>
      (radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] h) X) := by
  have hpair : Continuous (fun ξ : EuclVec => (X, ξ)) := continuous_const.prodMk continuous_id
  simpa only [Function.comp_def] using (continuous_conv_angProfile p m i k hh_cont hh_cs).comp hpair

lemma integral_bogBox_eq_r_θ_φ_t {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : Vec 4 → E} (hF : Continuous F) :
    ∫ q in bogBox, F q =
      ∫ r in Set.Ioo (0 : ℝ) 2, ∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in Set.Ioo (0 : ℝ) (2 * π),
        ∫ t in Set.Ioo (0 : ℝ) 2, F ![r, θ, φ, t] := by
  let e4 : Vec 4 ≃ᵐ ℝ × (ℝ × (ℝ × ℝ)) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) vec3ToTriple)
  have hmp : MeasurePreserving e4 volume (volume.prod (volume.prod (volume.prod volume))) :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).trans
      ((MeasurePreserving.id volume).prod vec3ToTriple_measurePreserving)
  have he4_apply : ∀ q : Vec 4, e4 q = (q 0, (q 1, (q 2, q 3))) := fun q => by
    simp [e4, vec3ToTriple, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodCongr,
      MeasurableEquiv.funUnique, Fin.tail]
  have he4_symm : ∀ r θ φ t : ℝ, e4.symm (r, (θ, (φ, t))) = ![r, θ, φ, t] := fun r θ φ t => by
    apply e4.injective
    rw [e4.apply_symm_apply, he4_apply]
    rfl
  let S : Set (ℝ × (ℝ × (ℝ × ℝ))) :=
    Set.Ioo (0 : ℝ) 2 ×ˢ (Set.Ioo (0 : ℝ) π ×ˢ (Set.Ioo (0 : ℝ) (2 * π) ×ˢ Set.Ioo (0 : ℝ) 2))
  have hS_meas : MeasurableSet S :=
    measurableSet_Ioo.prod (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo))
  have hpre : e4 ⁻¹' S = bogBox := by
    ext q
    simp only [Set.mem_preimage, S, Set.mem_prod, he4_apply, bogBox, Set.mem_univ_pi]
    constructor
    · intro h k; fin_cases k <;> tauto
    · intro h; exact ⟨h 0, h 1, h 2, h 3⟩
  have htr : ∫ q in bogBox, F q =
      ∫ p in S, F (e4.symm p) ∂(volume.prod (volume.prod (volume.prod volume))) := by
    rw [← hpre]
    have hcomp := (hmp.restrict_preimage hS_meas).integral_comp' (g := fun p => F (e4.symm p))
    rw [← hcomp]
    refine setIntegral_congr_fun (hpre ▸ bogBox_measurableSet) fun q _ => ?_
    simp
  rw [htr]
  have hint_bog : IntegrableOn F bogBox volume := integrableOn_bogBox_of_continuous hF
  have hint_S : IntegrableOn (fun p => F (e4.symm p)) S
      (volume.prod (volume.prod (volume.prod volume))) := by
    have hmpS := hmp.restrict_preimage hS_meas
    rw [IntegrableOn, ← hmpS.integrable_comp_emb e4.measurableEmbedding, hpre]
    exact hint_bog.congr_fun (fun q _ => by simp) bogBox_measurableSet
  have hmeas_prod : (volume.prod (volume.prod (volume.prod volume))).restrict S =
      (volume.restrict (Set.Ioo (0 : ℝ) 2)).prod
        ((volume.restrict (Set.Ioo (0 : ℝ) π)).prod
          ((volume.restrict (Set.Ioo (0 : ℝ) (2 * π))).prod
            (volume.restrict (Set.Ioo (0 : ℝ) 2)))) := by
    simp only [S, ← Measure.prod_restrict]
  unfold IntegrableOn at hint_S
  rw [hmeas_prod] at hint_S ⊢
  rw [MeasureTheory.integral_prod _ hint_S]
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hint_S.prod_right_ae] with r hr _
  rw [MeasureTheory.integral_prod _ (hr ‹_›)]
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp (hr ‹_›).prod_right_ae] with θ hθ _
  rw [MeasureTheory.integral_prod _ (hθ ‹_›)]
  refine setIntegral_congr_ae measurableSet_Ioo (Eventually.of_forall fun φ _ => ?_)
  refine setIntegral_congr_ae measurableSet_Ioo (Eventually.of_forall fun t _ => ?_)
  rw [he4_symm]

theorem sliceOp_eq_integral_sliceTerm {g : Vec 3 → ℝ} (hg_cd : ContDiff ℝ ∞ g)
    (hg_cs : HasCompactSupport g) (i k : Fin 3) (p m : ℕ) (f : CcInfB ℝ)
    {x : Vec 3} (hx : x ∈ unitBall) :
    ((sliceOp g i k p m f.1 x : ℝ) : ℂ) =
      ∫ ξ : EuclVec, sliceTerm ((toComplexE_hasCompactSupport hg_cs).toSchwartzMap (toComplexE_contDiff hg_cd))
        i k p m (toComplexE f.1) ξ (toE3 x) := by
  let gS : 𝓢(EuclVec, ℂ) := (toComplexE_hasCompactSupport hg_cs).toSchwartzMap (toComplexE_contDiff hg_cd)
  let fℂ : EuclVec → ℂ := toComplexE f.1
  have hlift : ((sliceOp g i k p m f.1 x : ℝ) : ℂ) =
      ∫ q in bogBox, (((q 0) ^ p * Real.sin (q 1) * sphDir (q 1) (q 2) i *
        sphDir (q 1) (q 2) k * (q 3) ^ m * g (x + q 3 • sphDir (q 1) (q 2)) *
        f.1 (x - q 0 • sphDir (q 1) (q 2)) : ℝ) : ℂ) := by
    unfold sliceOp
    have hint_b : Integrable (fun q : Vec 4 =>
        (q 0) ^ p * Real.sin (q 1) * sphDir (q 1) (q 2) i * sphDir (q 1) (q 2) k * (q 3) ^ m *
          g (x + q 3 • sphDir (q 1) (q 2)) * f.1 (x - q 0 • sphDir (q 1) (q 2)))
        (volume.restrict bogBox) :=
      integrableOn_bogBox_of_continuous ((sliceOp_integrand_contDiff hg_cd f.2.1 i k p m).continuous.comp
        (continuous_const.prodMk continuous_id))
    exact (Complex.ofRealCLM.integral_comp_comm hint_b).symm
  rw [hlift]

  let H : Vec 4 → EuclVec → ℂ := fun q ξ =>
    (((q 0) ^ p * Real.sin (q 1) * sphDir (q 1) (q 2) i * sphDir (q 1) (q 2) k * (q 3) ^ m : ℝ) : ℂ) *
      (𝓕 gS ξ) * Complex.exp (((2 * π * ⟪toE3 x + q 3 • toE3 (sphDir (q 1) (q 2)), ξ⟫ : ℝ) : ℂ) * Complex.I) *
      (f.1 (x - q 0 • sphDir (q 1) (q 2)) : ℂ)
  have hsub : ∀ q : Vec 4,
      (((q 0) ^ p * Real.sin (q 1) * sphDir (q 1) (q 2) i * sphDir (q 1) (q 2) k * (q 3) ^ m *
        g (x + q 3 • sphDir (q 1) (q 2)) * f.1 (x - q 0 • sphDir (q 1) (q 2)) : ℝ) : ℂ) =
      ∫ ξ : EuclVec, H q ξ := fun q => by
    have hinv : (g (x + q 3 • sphDir (q 1) (q 2)) : ℂ) =
        ∫ ξ : EuclVec, Complex.exp (((2 * π * ⟪toE3 x + q 3 • toE3 (sphDir (q 1) (q 2)), ξ⟫ : ℝ) : ℂ) * Complex.I) *
          (𝓕 gS ξ) := by
      have h1 := schwartz_fourierInv_eq gS (toE3 x + q 3 • toE3 (sphDir (q 1) (q 2)))
      have hval : gS (toE3 x + q 3 • toE3 (sphDir (q 1) (q 2))) =
          (g (x + q 3 • sphDir (q 1) (q 2)) : ℂ) := by
        change (g (ofE3 (toE3 x + q 3 • toE3 (sphDir (q 1) (q 2)))) : ℂ) = _
        simp [map_add, map_smul]
      rw [← hval]; exact h1
    push_cast
    rw [hinv]
    rw [← integral_const_mul, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only [H]; push_cast; ring
  rw [setIntegral_congr_fun bogBox_measurableSet fun q _ => hsub q]

  obtain ⟨Mf, hMf⟩ := f.2.2.1.exists_bound_of_continuous f.2.1.continuous
  have hMf0 : 0 ≤ Mf := (norm_nonneg (f.1 0)).trans (hMf 0)
  have hH_cont : Continuous (Function.uncurry H) := by
    have hr : Continuous (fun z : Vec 4 × EuclVec => z.1 0) := (continuous_apply 0).comp continuous_fst
    have hθ : Continuous (fun z : Vec 4 × EuclVec => z.1 1) := (continuous_apply 1).comp continuous_fst
    have hφ : Continuous (fun z : Vec 4 × EuclVec => z.1 2) := (continuous_apply 2).comp continuous_fst
    have ht : Continuous (fun z : Vec 4 × EuclVec => z.1 3) := (continuous_apply 3).comp continuous_fst
    have hω : Continuous (fun z : Vec 4 × EuclVec => sphDir (z.1 1) (z.1 2)) :=
      sphDir_contDiff.continuous.comp (hθ.prodMk hφ)
    have hc1 : Continuous (fun z : Vec 4 × EuclVec =>
        (((z.1 0) ^ p * Real.sin (z.1 1) * sphDir (z.1 1) (z.1 2) i *
          sphDir (z.1 1) (z.1 2) k * (z.1 3) ^ m : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (((((hr.pow p).mul (Real.continuous_sin.comp hθ)).mul ((continuous_apply i).comp hω)).mul
          ((continuous_apply k).comp hω)).mul (ht.pow m))
    have hc2 : Continuous (fun z : Vec 4 × EuclVec => 𝓕 gS z.2) := (𝓕 gS).continuous.comp continuous_snd
    have hc3 : Continuous (fun z : Vec 4 × EuclVec =>
        Complex.exp (((2 * π * ⟪toE3 x + z.1 3 • toE3 (sphDir (z.1 1) (z.1 2)), z.2⟫ : ℝ) : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul
        (continuous_inner.comp ((continuous_const.add (ht.smul (toE3.continuous.comp hω))).prodMk
          continuous_snd)))).mul continuous_const)
    have hc4 : Continuous (fun z : Vec 4 × EuclVec => (f.1 (x - z.1 0 • sphDir (z.1 1) (z.1 2)) : ℂ)) :=
      Complex.continuous_ofReal.comp (f.2.1.continuous.comp (continuous_const.sub (hr.smul hω)))
    exact ((hc1.mul hc2).mul hc3).mul hc4
  have hH_prod : Integrable (Function.uncurry H) ((volume.restrict bogBox).prod volume) := by
    have : IsFiniteMeasure (volume.restrict bogBox) := ⟨by rw [Measure.restrict_apply_univ]; exact bogBox_volume_lt_top⟩
    have hdom : Integrable (fun z : Vec 4 × EuclVec => ((2 : ℝ) ^ p * (2 : ℝ) ^ m * Mf) * ‖𝓕 gS z.2‖)
        ((volume.restrict bogBox).prod volume) := by
      have h1 : Integrable (fun _ : Vec 4 => (2 : ℝ) ^ p * (2 : ℝ) ^ m * Mf) (volume.restrict bogBox) :=
        integrable_const _
      have h2 : Integrable (fun ξ : EuclVec => ‖𝓕 gS ξ‖) volume := (𝓕 gS).integrable.norm
      exact h1.mul_prod h2
    refine hdom.mono' hH_cont.aestronglyMeasurable ?_
    have hae_bog : ∀ᵐ z : Vec 4 × EuclVec ∂((volume.restrict bogBox).prod volume), z.1 ∈ bogBox := by
      rw [show (volume.restrict bogBox).prod (volume : Measure EuclVec) =
          (volume.prod volume).restrict (bogBox ×ˢ (Set.univ : Set EuclVec)) by
        rw [← Measure.prod_restrict, Measure.restrict_univ]]
      filter_upwards [ae_restrict_mem (bogBox_measurableSet.prod MeasurableSet.univ)] with z hz
      exact hz.1
    filter_upwards [hae_bog] with z hz
    dsimp only [Function.uncurry, H]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hr0 : 0 < z.1 0 := (hz 0 trivial).1
    have hr2 : z.1 0 < 2 := (hz 0 trivial).2
    have ht0 : 0 < z.1 3 := (hz 3 trivial).1
    have ht2 : z.1 3 < 2 := (hz 3 trivial).2
    have hsin : |Real.sin (z.1 1)| ≤ 1 := Real.abs_sin_le_one _
    have hwi : |sphDir (z.1 1) (z.1 2) i| ≤ 1 := by
      have := coord_abs_le_euclNorm (sphDir (z.1 1) (z.1 2)) i
      rwa [euclNorm_sphDir] at this
    have hwk : |sphDir (z.1 1) (z.1 2) k| ≤ 1 := by
      have := coord_abs_le_euclNorm (sphDir (z.1 1) (z.1 2)) k
      rwa [euclNorm_sphDir] at this
    have hpref : |(z.1 0) ^ p * Real.sin (z.1 1) * sphDir (z.1 1) (z.1 2) i *
        sphDir (z.1 1) (z.1 2) k * (z.1 3) ^ m| ≤ (2 : ℝ) ^ p * (2 : ℝ) ^ m := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (pow_nonneg hr0.le p), abs_of_nonneg (pow_nonneg ht0.le m)]
      have hp_le : (z.1 0) ^ p ≤ (2 : ℝ) ^ p := pow_le_pow_left₀ hr0.le hr2.le p
      have hm_le : (z.1 3) ^ m ≤ (2 : ℝ) ^ m := pow_le_pow_left₀ ht0.le ht2.le m
      have h1 : (z.1 0) ^ p * |Real.sin (z.1 1)| ≤ (2 : ℝ) ^ p := by
        calc (z.1 0) ^ p * |Real.sin (z.1 1)| ≤ (2 : ℝ) ^ p * 1 :=
              mul_le_mul hp_le hsin (abs_nonneg _) (by positivity)
          _ = (2 : ℝ) ^ p := mul_one _
      have h2 : (z.1 0) ^ p * |Real.sin (z.1 1)| * |sphDir (z.1 1) (z.1 2) i| ≤ (2 : ℝ) ^ p := by
        calc _ ≤ (2 : ℝ) ^ p * 1 := mul_le_mul h1 hwi (abs_nonneg _) (by positivity)
          _ = (2 : ℝ) ^ p := mul_one _
      have h3 : (z.1 0) ^ p * |Real.sin (z.1 1)| * |sphDir (z.1 1) (z.1 2) i| *
          |sphDir (z.1 1) (z.1 2) k| ≤ (2 : ℝ) ^ p := by
        calc _ ≤ (2 : ℝ) ^ p * 1 := mul_le_mul h2 hwk (abs_nonneg _) (by positivity)
          _ = (2 : ℝ) ^ p := mul_one _
      exact mul_le_mul h3 hm_le (pow_nonneg ht0.le m) (by positivity)
    have hf_le : |f.1 (x - z.1 0 • sphDir (z.1 1) (z.1 2))| ≤ Mf := by
      simpa [Real.norm_eq_abs] using hMf (x - z.1 0 • sphDir (z.1 1) (z.1 2))
    calc
      |(z.1 0) ^ p * Real.sin (z.1 1) * sphDir (z.1 1) (z.1 2) i *
          sphDir (z.1 1) (z.1 2) k * (z.1 3) ^ m| * ‖𝓕 gS z.2‖ *
          |f.1 (x - z.1 0 • sphDir (z.1 1) (z.1 2))|
          ≤ ((2 : ℝ) ^ p * (2 : ℝ) ^ m) * ‖𝓕 gS z.2‖ * Mf :=
            mul_le_mul (mul_le_mul_of_nonneg_right hpref (norm_nonneg _)) hf_le
              (abs_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ p * (2 : ℝ) ^ m * Mf * ‖𝓕 gS z.2‖ := by ring
  change ∫ q in bogBox, ∫ ξ : EuclVec, Function.uncurry H (q, ξ) = _
  rw [← integral_prod _ hH_prod, integral_prod_symm _ hH_prod]

  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only [Function.uncurry]
  have hH_cont_ξ : Continuous (fun q : Vec 4 => H q ξ) :=
    hH_cont.comp (continuous_id.prodMk continuous_const)
  rw [integral_bogBox_eq_r_θ_φ_t hH_cont_ξ]

  have hK_int : Integrable (radKernel p (angProfile i k m ξ)) volume :=
    radKernel_integrable p (angProfile_contDiff i k m ξ).continuous
  have hconv_int : Integrable (fun z : EuclVec =>
      radKernel p (angProfile i k m ξ) z * fℂ (toE3 x - z)) volume := by
    refine (hK_int.norm.mul_const Mf).mono' ?_ (Eventually.of_forall fun z => ?_)
    · exact hK_int.aestronglyMeasurable.mul
        ((toComplexE_contDiff f.2.1).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    · rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      simpa [fℂ, toComplexE, Complex.norm_real] using hMf (ofE3 (toE3 x - z))
  have hconv_sph : (radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] fℂ) (toE3 x) =
      ∫ r in Set.Ioo (0 : ℝ) 2, ∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in Set.Ioo (0 : ℝ) (2 * π),
        (((r ^ p * Real.sin θ : ℝ) : ℂ) * angProfile i k m ξ (toE3 (sphDir θ φ)) *
          (f.1 (x - r • sphDir θ φ) : ℂ)) := by
    unfold MeasureTheory.convolution
    simp only [ContinuousLinearMap.mul_apply']
    have htr_E : ∫ z : EuclVec, radKernel p (angProfile i k m ξ) z * fℂ (toE3 x - z) =
        ∫ v : Vec 3, radKernel p (angProfile i k m ξ) (toE3 v) * fℂ (toE3 x - toE3 v) :=
      (toE3_measurePreserving.integral_comp toE3.toHomeomorph.measurableEmbedding
        (fun z : EuclVec => radKernel p (angProfile i k m ξ) z * fℂ (toE3 x - z))).symm
    rw [htr_E]
    have hconv_vec3 : Integrable (fun v : Vec 3 =>
        radKernel p (angProfile i k m ξ) (toE3 v) * fℂ (toE3 x - toE3 v)) volume :=
      toE3_measurePreserving.integrable_comp_of_integrable hconv_int
    rw [integral_eq_spherical hconv_vec3]

    have hzero_ge2 : ∀ r : ℝ, 2 ≤ r →
        (∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in Set.Ioo (0 : ℝ) (2 * π),
          (r ^ 2 * Real.sin θ) •
            (radKernel p (angProfile i k m ξ) (toE3 (r • sphDir θ φ)) *
              fℂ (toE3 x - toE3 (r • sphDir θ φ)))) = 0 := fun r hr => by
      have hpt : ∀ θ φ : ℝ, fℂ (toE3 x - toE3 (r • sphDir θ φ)) = 0 := fun θ φ => by
        have hnot : x - r • sphDir θ φ ∉ unitBall := by
          intro hmem
          have hx1 : euclNorm x < 1 := (mem_unitBall_iff_euclNorm x).mp hx
          have hsub1 : euclNorm (x - r • sphDir θ φ) < 1 := (mem_unitBall_iff_euclNorm _).mp hmem
          have htri : ‖toE3 (r • sphDir θ φ)‖ ≤ ‖toE3 x‖ + ‖toE3 (x - r • sphDir θ φ)‖ := by
            have heq : toE3 (r • sphDir θ φ) = toE3 x - toE3 (x - r • sphDir θ φ) := by
              rw [← map_sub]; congr 1; abel
            rw [heq]
            exact norm_sub_le _ _
          have hrnorm : ‖toE3 (r • sphDir θ φ)‖ = r := by
            rw [map_smul, norm_smul, Real.norm_of_nonneg (by linarith), norm_toE3, euclNorm_sphDir, mul_one]
          rw [hrnorm, norm_toE3, norm_toE3] at htri
          linarith
        have hfz : f.1 (x - r • sphDir θ φ) = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm => hnot (f.2.2.2 hm)
        change (f.1 (ofE3 (toE3 x - toE3 (r • sphDir θ φ))) : ℂ) = 0
        rw [← map_sub, ofE3_toE3, hfz, Complex.ofReal_zero]
      have hzero_pt : ∀ θ φ : ℝ,
          (r ^ 2 * Real.sin θ) •
            (radKernel p (angProfile i k m ξ) (toE3 (r • sphDir θ φ)) *
              fℂ (toE3 x - toE3 (r • sphDir θ φ))) = 0 := fun θ φ => by
        rw [hpt θ φ, mul_zero, smul_zero]
      simp_rw [hzero_pt]
      simp
    have hIoi_eq : ∫ r in Set.Ioi (0 : ℝ),
        (∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in Set.Ioo (0 : ℝ) (2 * π),
          (r ^ 2 * Real.sin θ) •
            (radKernel p (angProfile i k m ξ) (toE3 (r • sphDir θ φ)) *
              fℂ (toE3 x - toE3 (r • sphDir θ φ)))) =
        ∫ r in Set.Ioo (0 : ℝ) 2,
        (∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in Set.Ioo (0 : ℝ) (2 * π),
          (r ^ 2 * Real.sin θ) •
            (radKernel p (angProfile i k m ξ) (toE3 (r • sphDir θ φ)) *
              fℂ (toE3 x - toE3 (r • sphDir θ φ)))) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Eventually.of_forall fun r => ?_)
      by_cases h1 : 0 < r
      · by_cases h2 : r < 2
        · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr h1),
              Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨h1, h2⟩)]
        · push Not at h2
          rw [Set.indicator_of_mem (Set.mem_Ioi.mpr h1),
              Set.indicator_of_notMem (show r ∉ Set.Ioo (0 : ℝ) 2 by simp [h2]),
              hzero_ge2 r h2]
      · rw [Set.indicator_of_notMem (show r ∉ Set.Ioi (0 : ℝ) by simp [h1]),
            Set.indicator_of_notMem (show r ∉ Set.Ioo (0 : ℝ) 2 by simp [h1])]
    rw [hIoi_eq]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
    refine setIntegral_congr_fun measurableSet_Ioo fun φ _ => ?_
    have hrpos : 0 < r := hr.1
    have hnorm : ‖toE3 (r • sphDir θ φ)‖ = r := by
      rw [map_smul, norm_smul, Real.norm_of_nonneg hrpos.le, norm_toE3, euclNorm_sphDir, mul_one]
    have hne0 : toE3 (r • sphDir θ φ) ≠ 0 := by
      intro h0; have := congrArg norm h0; rw [hnorm, norm_zero] at this; linarith
    have hchi : chi r = 1 := chi_eq_one (by rw [abs_of_pos hrpos]; linarith [hr.2])
    have hunit : r⁻¹ • toE3 (r • sphDir θ φ) = toE3 (sphDir θ φ) := by
      rw [map_smul, smul_smul, inv_mul_cancel₀ hrpos.ne', one_smul]
    have hpow : r ^ 2 * r ^ ((p : ℤ) - 2) = r ^ p := by
      rw [← zpow_natCast r 2, ← zpow_add₀ hrpos.ne']
      have h2p : ((2 : ℕ) : ℤ) + ((p : ℤ) - 2) = (p : ℤ) := by omega
      rw [h2p, zpow_natCast]
    have hfval : fℂ (toE3 x - toE3 (r • sphDir θ φ)) = (f.1 (x - r • sphDir θ φ) : ℂ) := by
      change (f.1 (ofE3 (toE3 x - toE3 (r • sphDir θ φ))) : ℂ) = _
      rw [← map_sub, ofE3_toE3]
    unfold radKernel
    simp only [hne0, ↓reduceIte, hnorm, hchi, one_mul, hunit, hfval, Complex.real_smul]
    have hcast : ((r ^ 2 * Real.sin θ : ℝ) : ℂ) * ((r ^ ((p : ℤ) - 2) : ℝ) : ℂ) =
        ((r ^ p * Real.sin θ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      calc r ^ 2 * Real.sin θ * r ^ ((p : ℤ) - 2) = (r ^ 2 * r ^ ((p : ℤ) - 2)) * Real.sin θ := by ring
        _ = r ^ p * Real.sin θ := by rw [hpow]
    calc
      ((r ^ 2 * Real.sin θ : ℝ) : ℂ) *
          (((r ^ ((p : ℤ) - 2) : ℝ) : ℂ) * angProfile i k m ξ (toE3 (sphDir θ φ)) *
            (f.1 (x - r • sphDir θ φ) : ℂ))
          = (((r ^ 2 * Real.sin θ : ℝ) : ℂ) * ((r ^ ((p : ℤ) - 2) : ℝ) : ℂ)) *
              angProfile i k m ξ (toE3 (sphDir θ φ)) * (f.1 (x - r • sphDir θ φ) : ℂ) := by ring
      _ = ((r ^ p * Real.sin θ : ℝ) : ℂ) * angProfile i k m ξ (toE3 (sphDir θ φ)) *
            (f.1 (x - r • sphDir θ φ) : ℂ) := by rw [hcast]
  dsimp only [sliceTerm]
  rw [hconv_sph, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun φ _ => ?_
  unfold angProfile angExpInt
  rw [← integral_const_mul, ← integral_const_mul, ← integral_mul_const, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
  dsimp only [H]
  have hinner : ⟪toE3 x + t • toE3 (sphDir θ φ), ξ⟫ = ⟪toE3 x, ξ⟫ + t * ⟪toE3 (sphDir θ φ), ξ⟫ := by
    rw [inner_add_left, inner_smul_left, conj_trivial]
  have hexp : Complex.exp (((2 * π * ⟪toE3 x + t • toE3 (sphDir θ φ), ξ⟫ : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((2 * π * ⟪toE3 x, ξ⟫ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((2 * π * t * ⟪toE3 (sphDir θ φ), ξ⟫ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, hinner]
    congr 1; push_cast; ring
  have hw_i : (toE3 (sphDir θ φ)) i = sphDir θ φ i := rfl
  have hw_k : (toE3 (sphDir θ φ)) k = sphDir θ φ k := rfl
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, hw_i, hw_k]
  rw [hexp]
  push_cast; ring

lemma pderivE_integral_sliceTerm (gS : 𝓢(EuclVec, ℂ)) (i k : Fin 3) (p m : ℕ)
    {fℂ : EuclVec → ℂ} (hf_cd : ContDiff ℝ ∞ fℂ) (hf_cs : HasCompactSupport fℂ)
    (a : Fin 3) (X : EuclVec) :
    pderivE a (fun Y => ∫ ξ : EuclVec, sliceTerm gS i k p m fℂ ξ Y) X =
      ∫ ξ : EuclVec, sliceTermD1 gS i k p m fℂ a ξ X := by
  obtain ⟨M0, hM0⟩ := hf_cs.exists_bound_of_continuous hf_cd.continuous
  have hM0_nn : 0 ≤ M0 := (norm_nonneg (fℂ 0)).trans (hM0 0)
  have hex : ∀ c : Fin 3, ∃ M : ℝ, 0 ≤ M ∧ ∀ Y : EuclVec, ‖pderivE c fℂ Y‖ ≤ M := fun c => by
    obtain ⟨Mc, hMc⟩ := (hasCompactSupport_pderivE c hf_cs).exists_bound_of_continuous
      (contDiff_pderivE c hf_cd).continuous
    exact ⟨max Mc 0, le_max_right _ _, fun Y => (hMc Y).trans (le_max_left _ _)⟩
  choose Mc hMc0 hMc using hex
  set M1' : ℝ := ∑ c : Fin 3, Mc c
  have hM1'_nn : 0 ≤ M1' := Finset.sum_nonneg fun c _ => hMc0 c
  have hM1' : ∀ c : Fin 3, ∀ Y : EuclVec, ‖pderivE c fℂ Y‖ ≤ M1' := fun c Y =>
    (hMc c Y).trans (Finset.single_le_sum (fun d _ => hMc0 d) (Finset.mem_univ c))
  set Ck : ℝ := 12 * π * (3 : ℝ) ^ p * (2 : ℝ) ^ (m + 1)
  have hCk_nn : 0 ≤ Ck := by positivity
  let G : EuclVec → EuclVec → ℂ := fun Y ξ => sliceTerm gS i k p m fℂ ξ Y
  let G' : EuclVec → EuclVec → (EuclVec →L[ℝ] ℂ) := fun Y ξ =>
    fderiv ℝ (fun Z => sliceTerm gS i k p m fℂ ξ Z) Y
  have hG_cd : ∀ ξ : EuclVec, ContDiff ℝ ∞ (fun Y => sliceTerm gS i k p m fℂ ξ Y) := fun ξ => by
    have hK_int := radKernel_integrable p (angProfile_contDiff i k m ξ).continuous
    have hconv_cd : ContDiff ℝ ∞
        (radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] fℂ) :=
      hf_cs.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ) hK_int.locallyIntegrable hf_cd
    have hexp_cd : ContDiff ℝ ∞ (fun Y : EuclVec =>
        Complex.exp (((2 * π * ⟪Y, ξ⟫ : ℝ) : ℂ) * Complex.I)) :=
      Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul ((innerSL ℝ).flip ξ).contDiff)).mul contDiff_const)
    dsimp only [sliceTerm]
    exact (contDiff_const.mul hexp_cd).mul hconv_cd
  have hG'_apply : ∀ ξ Y (c : Fin 3), G' Y ξ (e3 c) = sliceTermD1 gS i k p m fℂ c ξ Y := fun ξ Y c => by
    have hK_int := radKernel_integrable p (angProfile_contDiff i k m ξ).continuous
    have hconv_cd : ContDiff ℝ ∞
        (radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] fℂ) :=
      hf_cs.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ) hK_int.locallyIntegrable hf_cd
    have hline := hasDerivAt_pderivE_line ((hG_cd ξ).differentiable (by simp) Y) c
    have hdu : HasDerivAt (fun u : ℝ =>
        (radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] fℂ) (Y + u • e3 c))
        ((radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] pderivE c fℂ) Y) 0 := by
      rw [← pderivE_convolution_right hK_int hf_cd hf_cs c Y]
      exact hasDerivAt_pderivE_line (hconv_cd.differentiable (by simp) Y) c
    have hdexp : HasDerivAt (fun u : ℝ =>
        Complex.exp (((2 * π * ⟪Y + u • e3 c, ξ⟫ : ℝ) : ℂ) * Complex.I))
        ((((2 * π * ξ c : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((2 * π * ⟪Y, ξ⟫ : ℝ) : ℂ) * Complex.I)) 0 := by
      have harg : (fun u : ℝ => ((2 * π * ⟪Y + u • e3 c, ξ⟫ : ℝ) : ℂ) * Complex.I) =
          fun u : ℝ => (u : ℂ) * (((2 * π * ξ c : ℝ) : ℂ) * Complex.I) +
            (((2 * π * ⟪Y, ξ⟫ : ℝ) : ℂ) * Complex.I) := by
        funext u
        rw [inner_add_left, inner_smul_left, conj_trivial, real_inner_comm ξ (e3 c), inner_e3_right]
        push_cast; ring
      have hlin : HasDerivAt (fun u : ℝ => ((2 * π * ⟪Y + u • e3 c, ξ⟫ : ℝ) : ℂ) * Complex.I)
          (((2 * π * ξ c : ℝ) : ℂ) * Complex.I) 0 := by
        rw [harg]
        have h := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
          (((2 * π * ξ c : ℝ) : ℂ) * Complex.I)).add_const
          (((2 * π * ⟪Y, ξ⟫ : ℝ) : ℂ) * Complex.I)
        simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] at h
        exact h
      simpa [mul_comm] using hlin.cexp
    have hprod := (hdexp.mul hdu).const_mul (𝓕 gS ξ)
    have heq_f : (fun u : ℝ => sliceTerm gS i k p m fℂ ξ (Y + u • e3 c)) = fun u => (𝓕 gS ξ) *
        (Complex.exp (((2 * π * ⟪Y + u • e3 c, ξ⟫ : ℝ) : ℂ) * Complex.I) *
          (radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] fℂ) (Y + u • e3 c)) :=
      funext fun u => by dsimp only [sliceTerm]; ring
    rw [heq_f] at hline
    have hu := hline.unique hprod
    simp only [zero_smul, add_zero] at hu
    change pderivE c (fun Z => sliceTerm gS i k p m fℂ ξ Z) Y = _
    rw [hu]; dsimp only [sliceTermD1]; ring
  let boundF : EuclVec → ℝ := fun ξ => 3 * ((2 * π * Ck * M0 + Ck * M1') * (1 + ‖ξ‖)) * ‖𝓕 gS ξ‖
  have hboundF_int : Integrable boundF volume := by
    have h := (schwartz_integrable_one_add_norm_pow_mul (𝓕 gS) 1).const_mul
      (3 * (2 * π * Ck * M0 + Ck * M1'))
    refine h.congr (Eventually.of_forall fun ξ => ?_)
    dsimp only [boundF]; rw [pow_one]; ring
  have hG'_norm : ∀ ξ Y, ‖G' Y ξ‖ ≤ boundF ξ := fun ξ Y => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by unfold boundF; positivity) fun v => ?_
    have hv_decomp : v = ∑ c : Fin 3, v c • e3 c := by
      ext j; simp [e3, eVec, Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
    have hlin_v : G' Y ξ v = ∑ c : Fin 3, (v c) • sliceTermD1 gS i k p m fℂ c ξ Y := by
      conv_lhs => rw [hv_decomp]
      rw [map_sum]
      exact Finset.sum_congr rfl fun c _ => by rw [map_smul, hG'_apply]
    rw [hlin_v]
    have hc_le : ∀ c : Fin 3, ‖sliceTermD1 gS i k p m fℂ c ξ Y‖ ≤
        ((2 * π * Ck * M0 + Ck * M1') * (1 + ‖ξ‖)) * ‖𝓕 gS ξ‖ := fun c => by
      dsimp only [sliceTermD1]
      rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      have ht1 : ‖(((2 * π * ξ c : ℝ) : ℂ) * Complex.I) *
          (radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] fℂ) Y‖ ≤
          2 * π * ‖ξ‖ * (Ck * M0) := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
            abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
        exact mul_le_mul (by gcongr; exact norm_apply_le_norm_euclVec ξ c)
          (norm_conv_angProfile_le p m i k hM0_nn hM0 ξ Y) (norm_nonneg _) (by positivity)
      have ht2 : ‖(radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] pderivE c fℂ) Y‖ ≤
          Ck * M1' := norm_conv_angProfile_le p m i k hM1'_nn (hM1' c) ξ Y
      have hsum := (norm_add_le _ _).trans (add_le_add ht1 ht2)
      have hlin : 2 * π * ‖ξ‖ * (Ck * M0) + Ck * M1' ≤ (2 * π * Ck * M0 + Ck * M1') * (1 + ‖ξ‖) := by
        nlinarith [norm_nonneg ξ, Real.pi_pos, mul_nonneg hCk_nn hM0_nn, mul_nonneg hCk_nn hM1'_nn]
      calc
        ‖𝓕 gS ξ‖ * _ ≤ ‖𝓕 gS ξ‖ * ((2 * π * Ck * M0 + Ck * M1') * (1 + ‖ξ‖)) :=
          mul_le_mul_of_nonneg_left (hsum.trans hlin) (norm_nonneg _)
        _ = _ := by ring
    calc
      ‖∑ c : Fin 3, (v c) • sliceTermD1 gS i k p m fℂ c ξ Y‖
          ≤ ∑ c : Fin 3, ‖(v c) • sliceTermD1 gS i k p m fℂ c ξ Y‖ := norm_sum_le _ _
      _ ≤ ∑ _c : Fin 3, (‖v‖ * (((2 * π * Ck * M0 + Ck * M1') * (1 + ‖ξ‖)) * ‖𝓕 gS ξ‖)) := by
          refine Finset.sum_le_sum fun c _ => ?_
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (norm_apply_le_norm_euclVec v c) (hc_le c) (norm_nonneg _) (norm_nonneg v)
      _ = boundF ξ * ‖v‖ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, boundF]; norm_num; ring
  have hG_cont_Y : ∀ Y : EuclVec, Continuous (G Y) := fun Y => by
    change Continuous (fun ξ : EuclVec => sliceTerm gS i k p m fℂ ξ Y)
    unfold sliceTerm
    exact ((𝓕 gS).continuous.mul (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_inner.comp ((continuous_const (y := Y)).prodMk continuous_id)))).mul
        continuous_const))).mul
      (continuous_conv_angProfile_snd p m i k hf_cd.continuous hf_cs Y)
  have hGX_int : Integrable (G X) volume := by
    refine ((𝓕 gS).integrable.norm.const_mul (Ck * M0)).mono' (hG_cont_Y X).aestronglyMeasurable
      (Eventually.of_forall fun ξ => ?_)
    dsimp only [G, sliceTerm]
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, mul_comm (Ck * M0)]
    exact mul_le_mul_of_nonneg_left (norm_conv_angProfile_le p m i k hM0_nn hM0 ξ X) (norm_nonneg _)
  have hG'_cont : Continuous (G' X) := by
    have hG'_eq : G' X = fun ξ => ∑ c : Fin 3,
        ((innerSL ℝ).flip (e3 c)).smulRight (sliceTermD1 gS i k p m fℂ c ξ X) := by
      funext ξ; ext v
      have hv_decomp : v = ∑ c : Fin 3, v c • e3 c := by
        ext j; simp [e3, eVec, Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
      conv_lhs => rw [hv_decomp]
      rw [map_sum]
      conv_rhs => rw [← ContinuousLinearMap.coe_coe, ContinuousLinearMap.toLinearMap_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_smul, hG'_apply]
      change v c • sliceTermD1 gS i k p m fℂ c ξ X =
        (((innerSL ℝ).flip (e3 c)).smulRight (sliceTermD1 gS i k p m fℂ c ξ X)) v
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.flip_apply,
        innerSL_apply_apply, inner_e3_right]
    rw [hG'_eq]
    refine continuous_finsetSum Finset.univ fun c _ => ?_
    have hc1 := continuous_conv_angProfile_snd p m i k hf_cd.continuous hf_cs X
    have hc2 := continuous_conv_angProfile_snd p m i k (contDiff_pderivE c hf_cd).continuous
      (hasCompactSupport_pderivE c hf_cs) X
    have hsc : Continuous (fun ξ : EuclVec => sliceTermD1 gS i k p m fℂ c ξ X) := by
      unfold sliceTermD1
      exact ((𝓕 gS).continuous.mul (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_inner.comp ((continuous_const (y := X)).prodMk continuous_id)))).mul
          continuous_const))).mul
        ((((Complex.continuous_ofReal.comp (continuous_const.mul (contDiff_euclCoord_real c).continuous)).mul
          continuous_const).mul hc1).add hc2)
    exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ EuclVec ℂ ((innerSL ℝ).flip (e3 c))).continuous.comp hsc
  have hF_fd := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume)
    (F := G) (F' := G') (x₀ := X) (s := Metric.ball X 1) (bound := boundF)
    (Metric.ball_mem_nhds X one_pos)
    (Eventually.of_forall fun Y => (hG_cont_Y Y).aestronglyMeasurable)
    hGX_int hG'_cont.aestronglyMeasurable
    (Eventually.of_forall fun ξ Y _ => hG'_norm ξ Y)
    hboundF_int
    (Eventually.of_forall fun ξ Y _ => ((hG_cd ξ).differentiable (by simp) Y).hasFDerivAt)
  have hG'_int : Integrable (G' X) volume :=
    hboundF_int.mono' hG'_cont.aestronglyMeasurable
      (Eventually.of_forall fun ξ => hG'_norm ξ X)
  change (fderiv ℝ (fun Y => ∫ ξ : EuclVec, G Y ξ) X) (e3 a) = _
  rw [hF_fd.fderiv, ContinuousLinearMap.integral_apply hG'_int (e3 a)]
  exact integral_congr_ae (Eventually.of_forall fun ξ => hG'_apply ξ X a)

lemma pderivE2_integral_sliceTerm (gS : 𝓢(EuclVec, ℂ)) (i k : Fin 3) (p m : ℕ)
    {fℂ : EuclVec → ℂ} (hf_cd : ContDiff ℝ ∞ fℂ) (hf_cs : HasCompactSupport fℂ)
    (a b : Fin 3) (X : EuclVec) :
    pderivE b (pderivE a (fun Y => ∫ ξ : EuclVec, sliceTerm gS i k p m fℂ ξ Y)) X =
      ∫ ξ : EuclVec, sliceTermD2 gS i k p m fℂ a b ξ X := by
  have hfun1 : pderivE a (fun Y => ∫ ξ : EuclVec, sliceTerm gS i k p m fℂ ξ Y) =
      fun Y => ∫ ξ : EuclVec, sliceTermD1 gS i k p m fℂ a ξ Y :=
    funext fun Y => pderivE_integral_sliceTerm gS i k p m hf_cd hf_cs a Y
  rw [hfun1]

  obtain ⟨M0, hM0⟩ := hf_cs.exists_bound_of_continuous hf_cd.continuous
  have hM0_nn : 0 ≤ M0 := (norm_nonneg (fℂ 0)).trans (hM0 0)
  have hex1 : ∀ c : Fin 3, ∃ M : ℝ, 0 ≤ M ∧ ∀ Y : EuclVec, ‖pderivE c fℂ Y‖ ≤ M := fun c => by
    obtain ⟨Mc, hMc⟩ := (hasCompactSupport_pderivE c hf_cs).exists_bound_of_continuous
      (contDiff_pderivE c hf_cd).continuous
    exact ⟨max Mc 0, le_max_right _ _, fun Y => (hMc Y).trans (le_max_left _ _)⟩
  choose M1c hM1c0 hM1c using hex1
  set M1 : ℝ := ∑ c : Fin 3, M1c c
  have hM1_nn : 0 ≤ M1 := Finset.sum_nonneg fun c _ => hM1c0 c
  have hM1_le : ∀ c : Fin 3, ∀ Y : EuclVec, ‖pderivE c fℂ Y‖ ≤ M1 := fun c Y =>
    (hM1c c Y).trans (Finset.single_le_sum (fun d _ => hM1c0 d) (Finset.mem_univ c))
  have hex2 : ∀ c : Fin 3, ∃ M : ℝ, 0 ≤ M ∧ ∀ Y : EuclVec, ‖pderivE c (pderivE a fℂ) Y‖ ≤ M := fun c => by
    obtain ⟨Mc, hMc⟩ := (hasCompactSupport_pderivE c (hasCompactSupport_pderivE a hf_cs)).exists_bound_of_continuous
      (contDiff_pderivE c (contDiff_pderivE a hf_cd)).continuous
    exact ⟨max Mc 0, le_max_right _ _, fun Y => (hMc Y).trans (le_max_left _ _)⟩
  choose M2c hM2c0 hM2c using hex2
  set M2 : ℝ := ∑ c : Fin 3, M2c c
  have hM2_nn : 0 ≤ M2 := Finset.sum_nonneg fun c _ => hM2c0 c
  have hM2_le : ∀ c : Fin 3, ∀ Y : EuclVec, ‖pderivE c (pderivE a fℂ) Y‖ ≤ M2 := fun c Y =>
    (hM2c c Y).trans (Finset.single_le_sum (fun d _ => hM2c0 d) (Finset.mem_univ c))
  set Ck : ℝ := 12 * π * (3 : ℝ) ^ p * (2 : ℝ) ^ (m + 1)
  have hCk_nn : 0 ≤ Ck := by positivity
  let G : EuclVec → EuclVec → ℂ := fun Y ξ => sliceTermD1 gS i k p m fℂ a ξ Y
  let G' : EuclVec → EuclVec → (EuclVec →L[ℝ] ℂ) := fun Y ξ =>
    fderiv ℝ (fun Z => sliceTermD1 gS i k p m fℂ a ξ Z) Y
  have hG_cd : ∀ ξ : EuclVec, ContDiff ℝ ∞ (fun Y => sliceTermD1 gS i k p m fℂ a ξ Y) := fun ξ => by
    have hK_int := radKernel_integrable p (angProfile_contDiff i k m ξ).continuous
    have hc0 := hf_cs.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ) hK_int.locallyIntegrable hf_cd
    have hc1 := (hasCompactSupport_pderivE a hf_cs).contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ)
      hK_int.locallyIntegrable (contDiff_pderivE a hf_cd)
    have hexp : ContDiff ℝ ∞ (fun Y : EuclVec =>
        Complex.exp (((2 * π * ⟪Y, ξ⟫ : ℝ) : ℂ) * Complex.I)) :=
      Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul ((innerSL ℝ).flip ξ).contDiff)).mul contDiff_const)
    unfold sliceTermD1
    exact (contDiff_const.mul hexp).mul ((contDiff_const.mul hc0).add hc1)
  have hG'_apply : ∀ ξ Y (c : Fin 3), G' Y ξ (e3 c) = sliceTermD2 gS i k p m fℂ a c ξ Y := fun ξ Y c => by
    have hK_int := radKernel_integrable p (angProfile_contDiff i k m ξ).continuous
    have hc0 := hf_cs.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ) hK_int.locallyIntegrable hf_cd
    have hc1 := (hasCompactSupport_pderivE a hf_cs).contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ)
      hK_int.locallyIntegrable (contDiff_pderivE a hf_cd)
    have hline := hasDerivAt_pderivE_line ((hG_cd ξ).differentiable (by simp) Y) c
    have hdu0 : HasDerivAt (fun u : ℝ =>
        (radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] fℂ) (Y + u • e3 c))
        ((radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] pderivE c fℂ) Y) 0 := by
      rw [← pderivE_convolution_right hK_int hf_cd hf_cs c Y]
      exact hasDerivAt_pderivE_line (hc0.differentiable (by simp) Y) c
    have hdu1 : HasDerivAt (fun u : ℝ =>
        (radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] pderivE a fℂ) (Y + u • e3 c))
        ((radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume]
          pderivE c (pderivE a fℂ)) Y) 0 := by
      rw [← pderivE_convolution_right hK_int (contDiff_pderivE a hf_cd) (hasCompactSupport_pderivE a hf_cs) c Y]
      exact hasDerivAt_pderivE_line (hc1.differentiable (by simp) Y) c
    have hdexp : HasDerivAt (fun u : ℝ =>
        Complex.exp (((2 * π * ⟪Y + u • e3 c, ξ⟫ : ℝ) : ℂ) * Complex.I))
        ((((2 * π * ξ c : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((2 * π * ⟪Y, ξ⟫ : ℝ) : ℂ) * Complex.I)) 0 := by
      have harg : (fun u : ℝ => ((2 * π * ⟪Y + u • e3 c, ξ⟫ : ℝ) : ℂ) * Complex.I) =
          fun u : ℝ => (u : ℂ) * (((2 * π * ξ c : ℝ) : ℂ) * Complex.I) +
            (((2 * π * ⟪Y, ξ⟫ : ℝ) : ℂ) * Complex.I) := by
        funext u
        rw [inner_add_left, inner_smul_left, conj_trivial, real_inner_comm ξ (e3 c), inner_e3_right]
        push_cast; ring
      have hlin : HasDerivAt (fun u : ℝ => ((2 * π * ⟪Y + u • e3 c, ξ⟫ : ℝ) : ℂ) * Complex.I)
          (((2 * π * ξ c : ℝ) : ℂ) * Complex.I) 0 := by
        rw [harg]
        have h := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
          (((2 * π * ξ c : ℝ) : ℂ) * Complex.I)).add_const
          (((2 * π * ⟪Y, ξ⟫ : ℝ) : ℂ) * Complex.I)
        simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] at h
        exact h
      simpa [mul_comm] using hlin.cexp
    have hdinner := (hdu0.const_mul (((2 * π * ξ a : ℝ) : ℂ) * Complex.I)).add hdu1
    have hprod := (hdexp.mul hdinner).const_mul (𝓕 gS ξ)
    have heq_f : (fun u : ℝ => sliceTermD1 gS i k p m fℂ a ξ (Y + u • e3 c)) = fun u => (𝓕 gS ξ) *
        (Complex.exp (((2 * π * ⟪Y + u • e3 c, ξ⟫ : ℝ) : ℂ) * Complex.I) *
          ((((2 * π * ξ a : ℝ) : ℂ) * Complex.I) *
              (radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] fℂ) (Y + u • e3 c) +
            (radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] pderivE a fℂ)
              (Y + u • e3 c))) :=
      funext fun u => by dsimp only [sliceTermD1]; ring
    rw [heq_f] at hline
    have hu := hline.unique hprod
    simp only [Pi.add_apply, zero_smul, add_zero] at hu
    change pderivE c (fun Z => sliceTermD1 gS i k p m fℂ a ξ Z) Y = _
    rw [hu]; dsimp only [sliceTermD2]; ring
  set K2 : ℝ := 4 * π ^ 2 * Ck * M0 + 4 * π * Ck * M1 + Ck * M2
  have hK2_nn : 0 ≤ K2 := by positivity
  let boundF : EuclVec → ℝ := fun ξ => 3 * (K2 * (1 + ‖ξ‖) ^ 2) * ‖𝓕 gS ξ‖
  have hboundF_int : Integrable boundF volume := by
    have h := (schwartz_integrable_one_add_norm_pow_mul (𝓕 gS) 2).const_mul (3 * K2)
    refine h.congr (Eventually.of_forall fun ξ => ?_)
    dsimp only [boundF]; ring
  have hD2_le : ∀ (c : Fin 3) (ξ Y : EuclVec),
      ‖sliceTermD2 gS i k p m fℂ a c ξ Y‖ ≤ K2 * (1 + ‖ξ‖) ^ 2 * ‖𝓕 gS ξ‖ := fun c ξ Y => by
    dsimp only [sliceTermD2]
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hξ : ∀ d : Fin 3, ‖(((2 * π * ξ d : ℝ) : ℂ) * Complex.I)‖ ≤ 2 * π * ‖ξ‖ := fun d => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
          abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      gcongr; exact norm_apply_le_norm_euclVec ξ d
    have ht1 : ‖((((2 * π * ξ c : ℝ) : ℂ) * Complex.I) * (((2 * π * ξ a : ℝ) : ℂ) * Complex.I)) *
        (radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] fℂ) Y‖ ≤
        4 * π ^ 2 * ‖ξ‖ ^ 2 * (Ck * M0) := by
      rw [norm_mul, norm_mul]
      have h12 := mul_le_mul (hξ c) (hξ a) (norm_nonneg _) (by positivity)
      have h123 := mul_le_mul h12 (norm_conv_angProfile_le p m i k hM0_nn hM0 ξ Y)
        (norm_nonneg _) (by positivity)
      linarith [show 2 * π * ‖ξ‖ * (2 * π * ‖ξ‖) * (Ck * M0) = 4 * π ^ 2 * ‖ξ‖ ^ 2 * (Ck * M0) by ring]
    have ht2 : ‖(((2 * π * ξ a : ℝ) : ℂ) * Complex.I) *
        (radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] pderivE c fℂ) Y‖ ≤
        2 * π * ‖ξ‖ * (Ck * M1) := by
      rw [norm_mul]
      exact mul_le_mul (hξ a) (norm_conv_angProfile_le p m i k hM1_nn (hM1_le c) ξ Y)
        (norm_nonneg _) (by positivity)
    have ht3 : ‖(((2 * π * ξ c : ℝ) : ℂ) * Complex.I) *
        (radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] pderivE a fℂ) Y‖ ≤
        2 * π * ‖ξ‖ * (Ck * M1) := by
      rw [norm_mul]
      exact mul_le_mul (hξ c) (norm_conv_angProfile_le p m i k hM1_nn (hM1_le a) ξ Y)
        (norm_nonneg _) (by positivity)
    have ht4 : ‖(radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume]
        pderivE c (pderivE a fℂ)) Y‖ ≤ Ck * M2 :=
      norm_conv_angProfile_le p m i k hM2_nn (hM2_le c) ξ Y
    have hsum : ‖((((2 * π * ξ c : ℝ) : ℂ) * Complex.I) * (((2 * π * ξ a : ℝ) : ℂ) * Complex.I)) *
          (radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] fℂ) Y +
        (((2 * π * ξ a : ℝ) : ℂ) * Complex.I) *
          (radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] pderivE c fℂ) Y +
        (((2 * π * ξ c : ℝ) : ℂ) * Complex.I) *
          (radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] pderivE a fℂ) Y +
        (radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume]
          pderivE c (pderivE a fℂ)) Y‖ ≤
        4 * π ^ 2 * ‖ξ‖ ^ 2 * (Ck * M0) + 2 * π * ‖ξ‖ * (Ck * M1) +
          2 * π * ‖ξ‖ * (Ck * M1) + Ck * M2 := by
      refine (norm_add4_le _ _ _ _).trans ?_
      linarith
    have hpoly : 4 * π ^ 2 * ‖ξ‖ ^ 2 * (Ck * M0) + 2 * π * ‖ξ‖ * (Ck * M1) +
        2 * π * ‖ξ‖ * (Ck * M1) + Ck * M2 ≤ K2 * (1 + ‖ξ‖) ^ 2 := by
      dsimp only [K2]
      have h0 : 0 ≤ 4 * π ^ 2 * Ck * M0 := by positivity
      have h1 : 0 ≤ 4 * π * Ck * M1 := by positivity
      have h2 : 0 ≤ Ck * M2 := by positivity
      nlinarith [norm_nonneg ξ, sq_nonneg ‖ξ‖]
    calc
      ‖𝓕 gS ξ‖ * _ ≤ ‖𝓕 gS ξ‖ * (K2 * (1 + ‖ξ‖) ^ 2) :=
        mul_le_mul_of_nonneg_left (hsum.trans hpoly) (norm_nonneg _)
      _ = K2 * (1 + ‖ξ‖) ^ 2 * ‖𝓕 gS ξ‖ := by ring
  have hG'_norm : ∀ ξ Y, ‖G' Y ξ‖ ≤ boundF ξ := fun ξ Y => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by unfold boundF; positivity) fun v => ?_
    have hv_decomp : v = ∑ c : Fin 3, v c • e3 c := by
      ext j; simp [e3, eVec, Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
    have hlin_v : G' Y ξ v = ∑ c : Fin 3, (v c) • sliceTermD2 gS i k p m fℂ a c ξ Y := by
      conv_lhs => rw [hv_decomp]
      rw [map_sum]
      exact Finset.sum_congr rfl fun c _ => by rw [map_smul, hG'_apply]
    rw [hlin_v]
    calc
      ‖∑ c : Fin 3, (v c) • sliceTermD2 gS i k p m fℂ a c ξ Y‖
          ≤ ∑ c : Fin 3, ‖(v c) • sliceTermD2 gS i k p m fℂ a c ξ Y‖ := norm_sum_le _ _
      _ ≤ ∑ _c : Fin 3, (‖v‖ * (K2 * (1 + ‖ξ‖) ^ 2 * ‖𝓕 gS ξ‖)) := by
          refine Finset.sum_le_sum fun c _ => ?_
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (norm_apply_le_norm_euclVec v c) (hD2_le c ξ Y) (norm_nonneg _) (norm_nonneg v)
      _ = boundF ξ * ‖v‖ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, boundF]; norm_num; ring
  have hG_cont_Y : ∀ Y : EuclVec, Continuous (G Y) := fun Y => by
    change Continuous (fun ξ : EuclVec => sliceTermD1 gS i k p m fℂ a ξ Y)
    unfold sliceTermD1
    have hc0 := continuous_conv_angProfile_snd p m i k hf_cd.continuous hf_cs Y
    have hc1 := continuous_conv_angProfile_snd p m i k (contDiff_pderivE a hf_cd).continuous
      (hasCompactSupport_pderivE a hf_cs) Y
    exact ((𝓕 gS).continuous.mul (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_inner.comp ((continuous_const (y := Y)).prodMk continuous_id)))).mul
        continuous_const))).mul
      ((((Complex.continuous_ofReal.comp (continuous_const.mul (contDiff_euclCoord_real a).continuous)).mul
        continuous_const).mul hc0).add hc1)
  have hGX_int : Integrable (G X) volume := by
    have hdom : Integrable (fun ξ : EuclVec => ((2 * π * Ck * M0 + Ck * M1) * (1 + ‖ξ‖)) * ‖𝓕 gS ξ‖) volume := by
      have h := (schwartz_integrable_one_add_norm_pow_mul (𝓕 gS) 1).const_mul (2 * π * Ck * M0 + Ck * M1)
      refine h.congr (Eventually.of_forall fun ξ => ?_); dsimp only; rw [pow_one]; ring
    refine hdom.mono' (hG_cont_Y X).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
    dsimp only [G, sliceTermD1]
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    have ht1 : ‖(((2 * π * ξ a : ℝ) : ℂ) * Complex.I) *
        (radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] fℂ) X‖ ≤
        2 * π * ‖ξ‖ * (Ck * M0) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
          abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      exact mul_le_mul (by gcongr; exact norm_apply_le_norm_euclVec ξ a)
        (norm_conv_angProfile_le p m i k hM0_nn hM0 ξ X) (norm_nonneg _) (by positivity)
    have ht2 : ‖(radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] pderivE a fℂ) X‖ ≤
        Ck * M1 := norm_conv_angProfile_le p m i k hM1_nn (hM1_le a) ξ X
    have hsum := (norm_add_le _ _).trans (add_le_add ht1 ht2)
    have hlin : 2 * π * ‖ξ‖ * (Ck * M0) + Ck * M1 ≤ (2 * π * Ck * M0 + Ck * M1) * (1 + ‖ξ‖) := by
      nlinarith [norm_nonneg ξ, Real.pi_pos, mul_nonneg hCk_nn hM0_nn, mul_nonneg hCk_nn hM1_nn]
    calc
      ‖𝓕 gS ξ‖ * _ ≤ ‖𝓕 gS ξ‖ * ((2 * π * Ck * M0 + Ck * M1) * (1 + ‖ξ‖)) :=
        mul_le_mul_of_nonneg_left (hsum.trans hlin) (norm_nonneg _)
      _ = _ := by ring
  have hG'_cont : Continuous (G' X) := by
    have hG'_eq : G' X = fun ξ => ∑ c : Fin 3,
        ((innerSL ℝ).flip (e3 c)).smulRight (sliceTermD2 gS i k p m fℂ a c ξ X) := by
      funext ξ; ext v
      have hv_decomp : v = ∑ c : Fin 3, v c • e3 c := by
        ext j; simp [e3, eVec, Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
      conv_lhs => rw [hv_decomp]
      rw [map_sum]
      conv_rhs => rw [← ContinuousLinearMap.coe_coe, ContinuousLinearMap.toLinearMap_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_smul, hG'_apply]
      change v c • sliceTermD2 gS i k p m fℂ a c ξ X =
        (((innerSL ℝ).flip (e3 c)).smulRight (sliceTermD2 gS i k p m fℂ a c ξ X)) v
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.flip_apply,
        innerSL_apply_apply, inner_e3_right]
    rw [hG'_eq]
    refine continuous_finsetSum Finset.univ fun c _ => ?_
    have hc0 := continuous_conv_angProfile_snd p m i k hf_cd.continuous hf_cs X
    have hca := continuous_conv_angProfile_snd p m i k (contDiff_pderivE a hf_cd).continuous
      (hasCompactSupport_pderivE a hf_cs) X
    have hcc := continuous_conv_angProfile_snd p m i k (contDiff_pderivE c hf_cd).continuous
      (hasCompactSupport_pderivE c hf_cs) X
    have hcca := continuous_conv_angProfile_snd p m i k
      (contDiff_pderivE c (contDiff_pderivE a hf_cd)).continuous
      (hasCompactSupport_pderivE c (hasCompactSupport_pderivE a hf_cs)) X
    have hξc : Continuous (fun ξ : EuclVec => (((2 * π * ξ c : ℝ) : ℂ) * Complex.I)) :=
      (Complex.continuous_ofReal.comp (continuous_const.mul (contDiff_euclCoord_real c).continuous)).mul
        continuous_const
    have hξa : Continuous (fun ξ : EuclVec => (((2 * π * ξ a : ℝ) : ℂ) * Complex.I)) :=
      (Complex.continuous_ofReal.comp (continuous_const.mul (contDiff_euclCoord_real a).continuous)).mul
        continuous_const
    have hsc : Continuous (fun ξ : EuclVec => sliceTermD2 gS i k p m fℂ a c ξ X) := by
      unfold sliceTermD2
      exact ((𝓕 gS).continuous.mul (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_inner.comp ((continuous_const (y := X)).prodMk continuous_id)))).mul
          continuous_const))).mul
        (((((hξc.mul hξa).mul hc0).add (hξa.mul hcc)).add (hξc.mul hca)).add hcca)
    exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ EuclVec ℂ ((innerSL ℝ).flip (e3 c))).continuous.comp hsc
  have hF_fd := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume)
    (F := G) (F' := G') (x₀ := X) (s := Metric.ball X 1) (bound := boundF)
    (Metric.ball_mem_nhds X one_pos)
    (Eventually.of_forall fun Y => (hG_cont_Y Y).aestronglyMeasurable)
    hGX_int hG'_cont.aestronglyMeasurable
    (Eventually.of_forall fun ξ Y _ => hG'_norm ξ Y)
    hboundF_int
    (Eventually.of_forall fun ξ Y _ => ((hG_cd ξ).differentiable (by simp) Y).hasFDerivAt)
  have hG'_int : Integrable (G' X) volume :=
    hboundF_int.mono' hG'_cont.aestronglyMeasurable
      (Eventually.of_forall fun ξ => hG'_norm ξ X)
  change (fderiv ℝ (fun Y => ∫ ξ : EuclVec, G Y ξ) X) (e3 b) = _
  rw [hF_fd.fderiv, ContinuousLinearMap.integral_apply hG'_int (e3 b)]
  refine integral_congr_ae (Eventually.of_forall fun ξ => hG'_apply ξ X b)

def C_slice1 (gS : 𝓢(EuclVec, ℂ)) (m : ℕ) : ℝ :=
  W_inv * (4 * (2 * π * C_ang1 m) ^ 2) *
    (∫ ξ : EuclVec, (1 + ‖ξ‖) ^ 10 * ‖𝓕 gS ξ‖ ^ 2) + 1

lemma C_slice1_pos (gS : 𝓢(EuclVec, ℂ)) (m : ℕ) : 0 < C_slice1 gS m := by
  unfold C_slice1
  have h1 := W_inv_pos
  have h2 : 0 ≤ ∫ ξ : EuclVec, (1 + ‖ξ‖) ^ 10 * ‖𝓕 gS ξ‖ ^ 2 :=
    integral_nonneg fun _ => by positivity
  have h3 : 0 ≤ W_inv * (4 * (2 * π * C_ang1 m) ^ 2) *
      (∫ ξ : EuclVec, (1 + ‖ξ‖) ^ 10 * ‖𝓕 gS ξ‖ ^ 2) := by positivity
  linarith

def C_slice2 (gS : 𝓢(EuclVec, ℂ)) (m : ℕ) : ℝ :=
  W_inv * (16 * (4 * π ^ 2 * C_ang2 m) ^ 2) *
    (∫ ξ : EuclVec, (1 + ‖ξ‖) ^ 14 * ‖𝓕 gS ξ‖ ^ 2) + 1

lemma C_slice2_pos (gS : 𝓢(EuclVec, ℂ)) (m : ℕ) : 0 < C_slice2 gS m := by
  unfold C_slice2
  have h1 := W_inv_pos
  have h2 : 0 ≤ ∫ ξ : EuclVec, (1 + ‖ξ‖) ^ 14 * ‖𝓕 gS ξ‖ ^ 2 :=
    integral_nonneg fun _ => by positivity
  have h3 : 0 ≤ W_inv * (16 * (4 * π ^ 2 * C_ang2 m) ^ 2) *
      (∫ ξ : EuclVec, (1 + ‖ξ‖) ^ 14 * ‖𝓕 gS ξ‖ ^ 2) := by positivity
  linarith

theorem integral_sq_pderiv_sliceOp_le {g : Vec 3 → ℝ} (hg_cd : ContDiff ℝ ∞ g)
    (hg_cs : HasCompactSupport g) (i k a : Fin 3) {p : ℕ} (hp : p ≤ 3) (m : ℕ)
    (f : CcInfB ℝ) :
    ∫ x in unitBall, (pderiv a (sliceOp g i k p m f.1) x) ^ 2 ≤
      C_slice1 ((toComplexE_hasCompactSupport hg_cs).toSchwartzMap (toComplexE_contDiff hg_cd)) m *
        ‖embedL2B f‖ ^ 2 := by
  let gS : 𝓢(EuclVec, ℂ) := (toComplexE_hasCompactSupport hg_cs).toSchwartzMap (toComplexE_contDiff hg_cd)
  let fℂ : EuclVec → ℂ := toComplexE f.1
  have hf_cd : ContDiff ℝ ∞ fℂ := toComplexE_contDiff f.2.1
  have hf_cs : HasCompactSupport fℂ := toComplexE_hasCompactSupport f.2.2.1
  let S : EuclVec → ℂ := fun Y => ∫ ξ : EuclVec, sliceTerm gS i k p m fℂ ξ Y

  have hagree : ∀ X ∈ Metric.ball (0 : EuclVec) 1,
      pderivE a (toComplexE (sliceOp g i k p m f.1)) X = pderivE a S X := fun X hX => by
    have hnhds : Metric.ball (0 : EuclVec) 1 ∈ 𝓝 X := Metric.isOpen_ball.mem_nhds hX
    have hev : toComplexE (sliceOp g i k p m f.1) =ᶠ[𝓝 X] S := by
      filter_upwards [hnhds] with Y hY
      have hyB : ofE3 Y ∈ unitBall := by rwa [← ofE3_preimage_unitBall] at hY
      have h := sliceOp_eq_integral_sliceTerm hg_cd hg_cs i k p m f hyB
      simpa [toComplexE, S, gS, fℂ] using h
    unfold pderivE
    rw [hev.fderiv_eq]
  have hLHS : ∫ x in unitBall, (pderiv a (sliceOp g i k p m f.1) x) ^ 2 =
      ∫ X in Metric.ball (0 : EuclVec) 1, ‖∫ ξ : EuclVec, sliceTermD1 gS i k p m fℂ a ξ X‖ ^ 2 := by
    have htr := (ofE3_measurePreserving.restrict_preimage unitBall_measurableSet).integral_comp
      ofE3.toHomeomorph.measurableEmbedding
      (fun x : Vec 3 => (pderiv a (sliceOp g i k p m f.1) x) ^ 2)
    rw [ofE3_preimage_unitBall] at htr
    rw [← htr]
    refine setIntegral_congr_fun measurableSet_ball fun X hX => ?_
    rw [← pderivE_integral_sliceTerm gS i k p m hf_cd hf_cs a X, ← hagree X hX,
        pderivE_toComplexE (sliceOp_contDiff hg_cd f.2.1 i k p m) a X,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hLHS]

  have hslice_X : ∀ ξ : EuclVec,
      ∫ X : EuclVec, ‖sliceTermD1 gS i k p m fℂ a ξ X‖ ^ 2 ≤
        (4 * (2 * π * C_ang1 m) ^ 2) * (1 + ‖ξ‖) ^ 4 * ‖𝓕 gS ξ‖ ^ 2 * ‖embedL2B f‖ ^ 2 := fun ξ => by
    have hK_int := radKernel_integrable p (angProfile_contDiff i k m ξ).continuous
    have hK_cs := radKernel_hasCompactSupport p (angProfile i k m ξ)
    have hFB1 : ∀ ζ : EuclVec, (1 + ‖ζ‖) * ‖𝓕 (radKernel p (angProfile i k m ξ)) ζ‖ ≤
        C_ang1 m * (1 + ‖ξ‖) := fun ζ => norm_fourier_radKernel_angProfile_ord1 hp i k m ξ ζ
    have hFB0 : ∀ ζ : EuclVec, ‖𝓕 (radKernel p (angProfile i k m ξ)) ζ‖ ≤
        C_ang1 m * (1 + ‖ξ‖) := fun ζ => by
      have h1 : (1 : ℝ) ≤ 1 + ‖ζ‖ := by linarith [norm_nonneg ζ]
      exact (le_mul_of_one_le_left (norm_nonneg _) h1).trans (hFB1 ζ)
    have hI0 := integral_norm_sq_conv_le hK_int hK_cs hf_cd hf_cs hFB0
    have hI1 := integral_norm_sq_pderivE_conv_le hK_int hK_cs hf_cd hf_cs a hFB1
    have hI1' : ∫ X : EuclVec, ‖(radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume]
          pderivE a fℂ) X‖ ^ 2 ≤ (2 * π * (C_ang1 m * (1 + ‖ξ‖))) ^ 2 * ∫ X : EuclVec, ‖fℂ X‖ ^ 2 := by
      refine (integral_congr_ae (Eventually.of_forall fun X => by
        rw [← pderivE_convolution_right hK_int hf_cd hf_cs a X])).trans_le hI1
    have hu0_int : Integrable (fun X : EuclVec =>
        ‖(radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] fℂ) X‖ ^ 2) volume :=
      integrable_norm_sq_eucl
        (hf_cs.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ) hK_int.locallyIntegrable hf_cd).continuous
        (hK_cs.convolution (ContinuousLinearMap.mul ℝ ℂ) hf_cs)
    have hu1_int : Integrable (fun X : EuclVec =>
        ‖(radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] pderivE a fℂ) X‖ ^ 2) volume :=
      integrable_norm_sq_eucl
        ((hasCompactSupport_pderivE a hf_cs).contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ)
          hK_int.locallyIntegrable (contDiff_pderivE a hf_cd)).continuous
        (hK_cs.convolution (ContinuousLinearMap.mul ℝ ℂ) (hasCompactSupport_pderivE a hf_cs))
    have hpt : ∀ X : EuclVec, ‖sliceTermD1 gS i k p m fℂ a ξ X‖ ^ 2 ≤
        (2 * ‖𝓕 gS ξ‖ ^ 2) *
          ((2 * π * (1 + ‖ξ‖)) ^ 2 *
            ‖(radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] fℂ) X‖ ^ 2 +
           ‖(radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] pderivE a fℂ) X‖ ^ 2) := fun X => by
      dsimp only [sliceTermD1]
      rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, mul_pow]
      set u0 := (radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] fℂ) X
      set u1 := (radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] pderivE a fℂ) X
      have htri : ‖(((2 * π * ξ a : ℝ) : ℂ) * Complex.I) * u0 + u1‖ ≤
          (2 * π * (1 + ‖ξ‖)) * ‖u0‖ + ‖u1‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
            abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
        have hξa : |ξ a| ≤ 1 + ‖ξ‖ := (norm_apply_le_norm_euclVec ξ a).trans (by linarith)
        exact mul_le_mul_of_nonneg_right (by gcongr) (norm_nonneg u0)
      have hsq : ‖(((2 * π * ξ a : ℝ) : ℂ) * Complex.I) * u0 + u1‖ ^ 2 ≤
          2 * ((2 * π * (1 + ‖ξ‖)) ^ 2 * ‖u0‖ ^ 2 + ‖u1‖ ^ 2) := by
        have h1 : ‖(((2 * π * ξ a : ℝ) : ℂ) * Complex.I) * u0 + u1‖ ^ 2 ≤
            ((2 * π * (1 + ‖ξ‖)) * ‖u0‖ + ‖u1‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg ((2 * π * (1 + ‖ξ‖)) * ‖u0‖ - ‖u1‖)]
      have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg ‖𝓕 gS ξ‖)
      linarith
    have hdom_int : Integrable (fun X : EuclVec => (2 * ‖𝓕 gS ξ‖ ^ 2) *
        ((2 * π * (1 + ‖ξ‖)) ^ 2 *
          ‖(radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] fℂ) X‖ ^ 2 +
         ‖(radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] pderivE a fℂ) X‖ ^ 2)) volume :=
      ((hu0_int.const_mul _).add hu1_int).const_mul _
    have hmono := integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) hdom_int
      (Eventually.of_forall hpt)
    rw [integral_const_mul, integral_add (hu0_int.const_mul _) hu1_int, integral_const_mul] at hmono
    rw [integral_norm_sq_toComplexE f] at hI0 hI1'
    have h1le : (1 : ℝ) ≤ (1 + ‖ξ‖) ^ 2 := by nlinarith [norm_nonneg ξ]
    have h1pow : (1 + ‖ξ‖) ^ 2 ≤ (1 + ‖ξ‖) ^ 4 := by nlinarith [sq_nonneg (1 + ‖ξ‖)]
    refine hmono.trans ?_
    have hsum : ((2 * π * (1 + ‖ξ‖)) ^ 2 *
          ∫ X : EuclVec, ‖(radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] fℂ) X‖ ^ 2) +
        (∫ X : EuclVec, ‖(radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] pderivE a fℂ) X‖ ^ 2) ≤
        2 * (2 * π * C_ang1 m) ^ 2 * (1 + ‖ξ‖) ^ 4 * ‖embedL2B f‖ ^ 2 := by
      have ha : (2 * π * (1 + ‖ξ‖)) ^ 2 * ∫ X : EuclVec,
            ‖(radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] fℂ) X‖ ^ 2 ≤
          (2 * π * C_ang1 m) ^ 2 * (1 + ‖ξ‖) ^ 4 * ‖embedL2B f‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_left hI0 (sq_nonneg (2 * π * (1 + ‖ξ‖)))
        linarith [show (2 * π * (1 + ‖ξ‖)) ^ 2 * ((C_ang1 m * (1 + ‖ξ‖)) ^ 2 * ‖embedL2B f‖ ^ 2) =
            (2 * π * C_ang1 m) ^ 2 * (1 + ‖ξ‖) ^ 4 * ‖embedL2B f‖ ^ 2 by ring]
      have hb : ∫ X : EuclVec, ‖(radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume]
            pderivE a fℂ) X‖ ^ 2 ≤ (2 * π * C_ang1 m) ^ 2 * (1 + ‖ξ‖) ^ 4 * ‖embedL2B f‖ ^ 2 := by
        refine hI1'.trans ?_
        have hfac : (2 * π * (C_ang1 m * (1 + ‖ξ‖))) ^ 2 = (2 * π * C_ang1 m) ^ 2 * (1 + ‖ξ‖) ^ 2 := by ring
        rw [hfac]
        have : 0 ≤ (2 * π * C_ang1 m) ^ 2 * ‖embedL2B f‖ ^ 2 := by positivity
        nlinarith
      linarith
    have := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 2 * ‖𝓕 gS ξ‖ ^ 2)
    linarith

  have hD1_joint_cont : Continuous (fun q : EuclVec × EuclVec =>
      (1 + ‖q.2‖) ^ 6 * ‖sliceTermD1 gS i k p m fℂ a q.2 q.1‖ ^ 2) := by
    have hc0 := continuous_conv_angProfile p m i k hf_cd.continuous hf_cs
    have hc1 := continuous_conv_angProfile p m i k (contDiff_pderivE a hf_cd).continuous
      (hasCompactSupport_pderivE a hf_cs)
    have hterm : Continuous (fun q : EuclVec × EuclVec => sliceTermD1 gS i k p m fℂ a q.2 q.1) :=
      (((𝓕 gS).continuous.comp continuous_snd).mul (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_inner)).mul continuous_const))).mul
        ((((Complex.continuous_ofReal.comp (continuous_const.mul
          ((contDiff_euclCoord_real a).continuous.comp continuous_snd))).mul continuous_const).mul hc0).add hc1)
    exact ((continuous_const.add (continuous_norm.comp continuous_snd)).pow 6).mul (hterm.norm.pow 2)
  have hD1_prod : Integrable (fun q : EuclVec × EuclVec =>
      (1 + ‖q.2‖) ^ 6 * ‖sliceTermD1 gS i k p m fℂ a q.2 q.1‖ ^ 2) (volume.prod volume) := by
    rw [integrable_prod_iff' hD1_joint_cont.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun ξ => ?_, ?_⟩
    · have hK_cs := radKernel_hasCompactSupport p (angProfile i k m ξ)
      have hcs_s : HasCompactSupport (fun X : EuclVec =>
          (1 + ‖ξ‖) ^ 6 * ‖sliceTermD1 gS i k p m fℂ a ξ X‖ ^ 2) := by
        have hs0 := hK_cs.convolution (μ := volume) (ContinuousLinearMap.mul ℝ ℂ) hf_cs
        have hs1 := hK_cs.convolution (μ := volume) (ContinuousLinearMap.mul ℝ ℂ) (hasCompactSupport_pderivE a hf_cs)
        refine HasCompactSupport.of_support_subset_isCompact (hs0.union hs1) fun X hX => ?_
        by_contra hnot
        simp only [Set.mem_union, not_or] at hnot
        have h0 := image_eq_zero_of_notMem_tsupport hnot.1
        have h1 := image_eq_zero_of_notMem_tsupport hnot.2
        exact hX (by simp [sliceTermD1, h0, h1])
      exact (hD1_joint_cont.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport hcs_s
    · have hdom_ξ : Integrable (fun ξ : EuclVec =>
          ((4 * (2 * π * C_ang1 m) ^ 2) * ‖embedL2B f‖ ^ 2) * ((1 + ‖ξ‖) ^ 10 * ‖𝓕 gS ξ‖ ^ 2)) volume :=
        (schwartz_integrable_one_add_norm_pow_mul_sq (𝓕 gS) 10).const_mul _
      refine hdom_ξ.mono' hD1_joint_cont.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
        (Eventually.of_forall fun ξ => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => by positivity)]
      have heq_norm : (∫ X : EuclVec, ‖(1 + ‖ξ‖) ^ 6 * ‖sliceTermD1 gS i k p m fℂ a ξ X‖ ^ 2‖) =
          (1 + ‖ξ‖) ^ 6 * ∫ X : EuclVec, ‖sliceTermD1 gS i k p m fℂ a ξ X‖ ^ 2 := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun X => Real.norm_of_nonneg (by positivity))
      rw [heq_norm]
      have hmul := mul_le_mul_of_nonneg_left (hslice_X ξ) (by positivity : (0 : ℝ) ≤ (1 + ‖ξ‖) ^ 6)
      linarith [show (1 + ‖ξ‖) ^ 6 * ((4 * (2 * π * C_ang1 m) ^ 2) * (1 + ‖ξ‖) ^ 4 * ‖𝓕 gS ξ‖ ^ 2 *
          ‖embedL2B f‖ ^ 2) = (4 * (2 * π * C_ang1 m) ^ 2) * ‖embedL2B f‖ ^ 2 *
          ((1 + ‖ξ‖) ^ 10 * ‖𝓕 gS ξ‖ ^ 2) by ring]

  have hCS_X : ∀ X : EuclVec,
      ‖∫ ξ : EuclVec, sliceTermD1 gS i k p m fℂ a ξ X‖ ^ 2 ≤
        W_inv * ∫ ξ : EuclVec, (1 + ‖ξ‖) ^ 6 * ‖sliceTermD1 gS i k p m fℂ a ξ X‖ ^ 2 := fun X => by
    obtain ⟨M0, hM0⟩ := hf_cs.exists_bound_of_continuous hf_cd.continuous
    have hM0_nn : 0 ≤ M0 := (norm_nonneg (fℂ 0)).trans (hM0 0)
    obtain ⟨M1, hM1⟩ := (hasCompactSupport_pderivE a hf_cs).exists_bound_of_continuous
      (contDiff_pderivE a hf_cd).continuous
    have hM1_nn : 0 ≤ M1 := (norm_nonneg (pderivE a fℂ 0)).trans (hM1 0)
    set Ck : ℝ := 12 * π * (3 : ℝ) ^ p * (2 : ℝ) ^ (m + 1)
    have hCk_nn : 0 ≤ Ck := by positivity
    have hpt_le : ∀ ξ : EuclVec, ‖sliceTermD1 gS i k p m fℂ a ξ X‖ ≤
        (2 * π * Ck * M0 + Ck * M1) * (1 + ‖ξ‖) * ‖𝓕 gS ξ‖ := fun ξ => by
      dsimp only [sliceTermD1]
      rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      have ht1 : ‖(((2 * π * ξ a : ℝ) : ℂ) * Complex.I) *
          (radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] fℂ) X‖ ≤
          2 * π * ‖ξ‖ * (Ck * M0) := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
            abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
        exact mul_le_mul (by gcongr; exact norm_apply_le_norm_euclVec ξ a)
          (norm_conv_angProfile_le p m i k hM0_nn hM0 ξ X) (norm_nonneg _) (by positivity)
      have ht2 : ‖(radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] pderivE a fℂ) X‖ ≤
          Ck * M1 := norm_conv_angProfile_le p m i k hM1_nn hM1 ξ X
      have hsum := (norm_add_le _ _).trans (add_le_add ht1 ht2)
      have hlin : 2 * π * ‖ξ‖ * (Ck * M0) + Ck * M1 ≤ (2 * π * Ck * M0 + Ck * M1) * (1 + ‖ξ‖) := by
        nlinarith [norm_nonneg ξ, Real.pi_pos, mul_nonneg hCk_nn hM0_nn, mul_nonneg hCk_nn hM1_nn]
      calc ‖𝓕 gS ξ‖ * _ ≤ ‖𝓕 gS ξ‖ * ((2 * π * Ck * M0 + Ck * M1) * (1 + ‖ξ‖)) :=
            mul_le_mul_of_nonneg_left (hsum.trans hlin) (norm_nonneg _)
        _ = _ := by ring
    have hcont_ξ : Continuous (fun ξ : EuclVec => sliceTermD1 gS i k p m fℂ a ξ X) := by
      have hc0 := continuous_conv_angProfile_snd p m i k hf_cd.continuous hf_cs X
      have hc1 := continuous_conv_angProfile_snd p m i k (contDiff_pderivE a hf_cd).continuous
        (hasCompactSupport_pderivE a hf_cs) X
      unfold sliceTermD1
      exact ((𝓕 gS).continuous.mul (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_inner.comp ((continuous_const (y := X)).prodMk continuous_id)))).mul
          continuous_const))).mul
        ((((Complex.continuous_ofReal.comp (continuous_const.mul (contDiff_euclCoord_real a).continuous)).mul
          continuous_const).mul hc0).add hc1)
    have hF1_int : Integrable (fun ξ : EuclVec => sliceTermD1 gS i k p m fℂ a ξ X) volume := by
      have hdom := (schwartz_integrable_one_add_norm_pow_mul (𝓕 gS) 1).const_mul (2 * π * Ck * M0 + Ck * M1)
      refine hdom.mono' hcont_ξ.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
      refine (hpt_le ξ).trans (le_of_eq ?_); rw [pow_one]; ring
    have hF2_int : Integrable (fun ξ : EuclVec =>
        (1 + ‖ξ‖) ^ 6 * ‖sliceTermD1 gS i k p m fℂ a ξ X‖ ^ 2) volume := by
      have hdom := (schwartz_integrable_one_add_norm_pow_mul_sq (𝓕 gS) 8).const_mul
        ((2 * π * Ck * M0 + Ck * M1) ^ 2)
      refine hdom.mono' (((continuous_const.add continuous_norm).pow 6).mul
        (hcont_ξ.norm.pow 2)).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (hpt_le ξ) 2
      have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ (1 + ‖ξ‖) ^ 6)
      linarith [show (1 + ‖ξ‖) ^ 6 * ((2 * π * Ck * M0 + Ck * M1) * (1 + ‖ξ‖) * ‖𝓕 gS ξ‖) ^ 2 =
          (2 * π * Ck * M0 + Ck * M1) ^ 2 * ((1 + ‖ξ‖) ^ 8 * ‖𝓕 gS ξ‖ ^ 2) by ring]
    exact sq_norm_integral_le_invWeight hF1_int hF2_int
  have hRHS_int : Integrable (fun X : EuclVec =>
      W_inv * ∫ ξ : EuclVec, (1 + ‖ξ‖) ^ 6 * ‖sliceTermD1 gS i k p m fℂ a ξ X‖ ^ 2) volume :=
    hD1_prod.integral_prod_left.const_mul W_inv
  have hLHS_intOn : IntegrableOn (fun X : EuclVec =>
      ‖∫ ξ : EuclVec, sliceTermD1 gS i k p m fℂ a ξ X‖ ^ 2) (Metric.ball (0 : EuclVec) 1) volume := by
    refine hRHS_int.integrableOn.mono' ?_ (Eventually.of_forall fun X => ?_)
    · have hcont : Continuous (fun X : EuclVec => ‖pderivE a (toComplexE (sliceOp g i k p m f.1)) X‖ ^ 2) :=
        (contDiff_pderivE a (toComplexE_contDiff (sliceOp_contDiff hg_cd f.2.1 i k p m))).continuous.norm.pow 2
      refine hcont.aestronglyMeasurable.restrict.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with X hX
      rw [hagree X hX, pderivE_integral_sliceTerm gS i k p m hf_cd hf_cs a X]
    · rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hCS_X X
  calc
    ∫ X in Metric.ball (0 : EuclVec) 1, ‖∫ ξ : EuclVec, sliceTermD1 gS i k p m fℂ a ξ X‖ ^ 2
        ≤ ∫ X in Metric.ball (0 : EuclVec) 1,
            W_inv * ∫ ξ : EuclVec, (1 + ‖ξ‖) ^ 6 * ‖sliceTermD1 gS i k p m fℂ a ξ X‖ ^ 2 :=
          setIntegral_mono_on hLHS_intOn hRHS_int.integrableOn measurableSet_ball fun X _ => hCS_X X
    _ ≤ ∫ X : EuclVec, W_inv * ∫ ξ : EuclVec, (1 + ‖ξ‖) ^ 6 * ‖sliceTermD1 gS i k p m fℂ a ξ X‖ ^ 2 :=
          setIntegral_le_integral hRHS_int (Eventually.of_forall fun _ =>
            mul_nonneg W_inv_pos.le (integral_nonneg fun _ => by positivity))
    _ = W_inv * ∫ ξ : EuclVec, ∫ X : EuclVec, (1 + ‖ξ‖) ^ 6 * ‖sliceTermD1 gS i k p m fℂ a ξ X‖ ^ 2 := by
          rw [integral_const_mul, ← integral_prod _ hD1_prod, integral_prod_symm _ hD1_prod]
    _ ≤ W_inv * ∫ ξ : EuclVec,
          ((4 * (2 * π * C_ang1 m) ^ 2) * ‖embedL2B f‖ ^ 2) * ((1 + ‖ξ‖) ^ 10 * ‖𝓕 gS ξ‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left (integral_mono hD1_prod.integral_prod_right
            ((schwartz_integrable_one_add_norm_pow_mul_sq (𝓕 gS) 10).const_mul _) fun ξ => ?_) W_inv_pos.le
          rw [integral_const_mul]
          have hmul := mul_le_mul_of_nonneg_left (hslice_X ξ) (by positivity : (0 : ℝ) ≤ (1 + ‖ξ‖) ^ 6)
          linarith [show (1 + ‖ξ‖) ^ 6 * ((4 * (2 * π * C_ang1 m) ^ 2) * (1 + ‖ξ‖) ^ 4 * ‖𝓕 gS ξ‖ ^ 2 *
              ‖embedL2B f‖ ^ 2) = (4 * (2 * π * C_ang1 m) ^ 2) * ‖embedL2B f‖ ^ 2 *
              ((1 + ‖ξ‖) ^ 10 * ‖𝓕 gS ξ‖ ^ 2) by ring]
    _ = (W_inv * (4 * (2 * π * C_ang1 m) ^ 2) *
          ∫ ξ : EuclVec, (1 + ‖ξ‖) ^ 10 * ‖𝓕 gS ξ‖ ^ 2) * ‖embedL2B f‖ ^ 2 := by
          rw [integral_const_mul]; ring
    _ ≤ C_slice1 gS m * ‖embedL2B f‖ ^ 2 := by
          unfold C_slice1; nlinarith [sq_nonneg ‖embedL2B f‖]

private lemma sliceTermD2_L2_X_le (gS : 𝓢(EuclVec, ℂ)) (i k a b : Fin 3)
    {p : ℕ} (hp1 : 1 ≤ p) (hp3 : p ≤ 3) (m : ℕ) (f : CcInfB ℝ) (ξ : EuclVec) :
    ∫ X : EuclVec, ‖sliceTermD2 gS i k p m (toComplexE f.1) a b ξ X‖ ^ 2 ≤
      (16 * (4 * π ^ 2 * C_ang2 m) ^ 2) * (1 + ‖ξ‖) ^ 8 * ‖𝓕 gS ξ‖ ^ 2 * ‖embedL2B f‖ ^ 2 := by
  let fℂ : EuclVec → ℂ := toComplexE f.1
  have hf_cd : ContDiff ℝ ∞ fℂ := toComplexE_contDiff f.2.1
  have hf_cs : HasCompactSupport fℂ := toComplexE_hasCompactSupport f.2.2.1
  have hK_int := radKernel_integrable p (angProfile_contDiff i k m ξ).continuous
  have hK_cs := radKernel_hasCompactSupport p (angProfile i k m ξ)
  have hFB2 : ∀ ζ : EuclVec, (1 + ‖ζ‖) ^ 2 * ‖𝓕 (radKernel p (angProfile i k m ξ)) ζ‖ ≤
      C_ang2 m * (1 + ‖ξ‖) ^ 2 := fun ζ => norm_fourier_radKernel_angProfile_ord2 hp1 hp3 i k m ξ ζ
  have hFB1 : ∀ ζ : EuclVec, (1 + ‖ζ‖) * ‖𝓕 (radKernel p (angProfile i k m ξ)) ζ‖ ≤
      C_ang2 m * (1 + ‖ξ‖) ^ 2 := fun ζ => by
    have h1 : 1 + ‖ζ‖ ≤ (1 + ‖ζ‖) ^ 2 := by nlinarith [norm_nonneg ζ]
    exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans (hFB2 ζ)
  have hFB0 : ∀ ζ : EuclVec, ‖𝓕 (radKernel p (angProfile i k m ξ)) ζ‖ ≤
      C_ang2 m * (1 + ‖ξ‖) ^ 2 := fun ζ => by
    have h1 : (1 : ℝ) ≤ 1 + ‖ζ‖ := by linarith [norm_nonneg ζ]
    exact (le_mul_of_one_le_left (norm_nonneg _) h1).trans (hFB1 ζ)
  have hI0 := integral_norm_sq_conv_le hK_int hK_cs hf_cd hf_cs hFB0
  have hIa : ∫ X : EuclVec, ‖(radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume]
        pderivE a fℂ) X‖ ^ 2 ≤ (2 * π * (C_ang2 m * (1 + ‖ξ‖) ^ 2)) ^ 2 * ∫ X : EuclVec, ‖fℂ X‖ ^ 2 :=
    (integral_congr_ae (Eventually.of_forall fun X => by
      rw [← pderivE_convolution_right hK_int hf_cd hf_cs a X])).trans_le
      (integral_norm_sq_pderivE_conv_le hK_int hK_cs hf_cd hf_cs a hFB1)
  have hIb : ∫ X : EuclVec, ‖(radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume]
        pderivE b fℂ) X‖ ^ 2 ≤ (2 * π * (C_ang2 m * (1 + ‖ξ‖) ^ 2)) ^ 2 * ∫ X : EuclVec, ‖fℂ X‖ ^ 2 :=
    (integral_congr_ae (Eventually.of_forall fun X => by
      rw [← pderivE_convolution_right hK_int hf_cd hf_cs b X])).trans_le
      (integral_norm_sq_pderivE_conv_le hK_int hK_cs hf_cd hf_cs b hFB1)
  have hIab : ∫ X : EuclVec, ‖(radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume]
        pderivE b (pderivE a fℂ)) X‖ ^ 2 ≤
      (4 * π ^ 2 * (C_ang2 m * (1 + ‖ξ‖) ^ 2)) ^ 2 * ∫ X : EuclVec, ‖fℂ X‖ ^ 2 := by
    refine (integral_congr_ae (Eventually.of_forall fun X => ?_)).trans_le
      (integral_norm_sq_pderivE2_conv_le hK_int hK_cs hf_cd hf_cs a b hFB2)
    have h1 : pderivE a (radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] fℂ) =
        radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] pderivE a fℂ :=
      funext fun Y => pderivE_convolution_right hK_int hf_cd hf_cs a Y
    rw [h1, pderivE_convolution_right hK_int (contDiff_pderivE a hf_cd)
      (hasCompactSupport_pderivE a hf_cs) b X]
  have hu0_int : Integrable (fun X : EuclVec =>
      ‖(radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] fℂ) X‖ ^ 2) volume :=
    integrable_norm_sq_eucl
      (hf_cs.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ) hK_int.locallyIntegrable hf_cd).continuous
      (hK_cs.convolution (ContinuousLinearMap.mul ℝ ℂ) hf_cs)
  have hua_int : Integrable (fun X : EuclVec =>
      ‖(radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] pderivE a fℂ) X‖ ^ 2) volume :=
    integrable_norm_sq_eucl
      ((hasCompactSupport_pderivE a hf_cs).contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ)
        hK_int.locallyIntegrable (contDiff_pderivE a hf_cd)).continuous
      (hK_cs.convolution (ContinuousLinearMap.mul ℝ ℂ) (hasCompactSupport_pderivE a hf_cs))
  have hub_int : Integrable (fun X : EuclVec =>
      ‖(radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] pderivE b fℂ) X‖ ^ 2) volume :=
    integrable_norm_sq_eucl
      ((hasCompactSupport_pderivE b hf_cs).contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ)
        hK_int.locallyIntegrable (contDiff_pderivE b hf_cd)).continuous
      (hK_cs.convolution (ContinuousLinearMap.mul ℝ ℂ) (hasCompactSupport_pderivE b hf_cs))
  have huab_int : Integrable (fun X : EuclVec =>
      ‖(radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume]
        pderivE b (pderivE a fℂ)) X‖ ^ 2) volume :=
    integrable_norm_sq_eucl
      ((hasCompactSupport_pderivE b (hasCompactSupport_pderivE a hf_cs)).contDiff_convolution_right
        (ContinuousLinearMap.mul ℝ ℂ) hK_int.locallyIntegrable
        (contDiff_pderivE b (contDiff_pderivE a hf_cd))).continuous
      (hK_cs.convolution (ContinuousLinearMap.mul ℝ ℂ)
        (hasCompactSupport_pderivE b (hasCompactSupport_pderivE a hf_cs)))
  have hpt : ∀ X : EuclVec, ‖sliceTermD2 gS i k p m fℂ a b ξ X‖ ^ 2 ≤
      (4 * ‖𝓕 gS ξ‖ ^ 2) *
        (((4 * π ^ 2 * (1 + ‖ξ‖) ^ 2) ^ 2 *
            ‖(radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] fℂ) X‖ ^ 2 +
          (2 * π * (1 + ‖ξ‖)) ^ 2 *
            ‖(radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] pderivE b fℂ) X‖ ^ 2) +
         ((2 * π * (1 + ‖ξ‖)) ^ 2 *
            ‖(radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] pderivE a fℂ) X‖ ^ 2 +
          ‖(radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume]
            pderivE b (pderivE a fℂ)) X‖ ^ 2)) := fun X => by
    dsimp only [sliceTermD2]
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, mul_pow]
    set u0 := (radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] fℂ) X
    set ub := (radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] pderivE b fℂ) X
    set ua := (radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] pderivE a fℂ) X
    set uab := (radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume]
      pderivE b (pderivE a fℂ)) X
    have hξd : ∀ d : Fin 3, ‖(((2 * π * ξ d : ℝ) : ℂ) * Complex.I)‖ ≤ 2 * π * (1 + ‖ξ‖) := fun d => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
          abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      gcongr; exact (norm_apply_le_norm_euclVec ξ d).trans (by linarith)
    have ha0 : ‖((((2 * π * ξ b : ℝ) : ℂ) * Complex.I) * (((2 * π * ξ a : ℝ) : ℂ) * Complex.I)) * u0‖ ≤
        (4 * π ^ 2 * (1 + ‖ξ‖) ^ 2) * ‖u0‖ := by
      rw [norm_mul, norm_mul]
      have h12 := mul_le_mul (hξd b) (hξd a) (norm_nonneg _) (by positivity)
      have h12' : 2 * π * (1 + ‖ξ‖) * (2 * π * (1 + ‖ξ‖)) = 4 * π ^ 2 * (1 + ‖ξ‖) ^ 2 := by ring
      rw [h12'] at h12
      exact mul_le_mul_of_nonneg_right h12 (norm_nonneg u0)
    have ha1 : ‖(((2 * π * ξ a : ℝ) : ℂ) * Complex.I) * ub‖ ≤ (2 * π * (1 + ‖ξ‖)) * ‖ub‖ := by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hξd a) (norm_nonneg ub)
    have ha2 : ‖(((2 * π * ξ b : ℝ) : ℂ) * Complex.I) * ua‖ ≤ (2 * π * (1 + ‖ξ‖)) * ‖ua‖ := by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hξd b) (norm_nonneg ua)
    have htri : ‖((((2 * π * ξ b : ℝ) : ℂ) * Complex.I) * (((2 * π * ξ a : ℝ) : ℂ) * Complex.I)) * u0 +
        (((2 * π * ξ a : ℝ) : ℂ) * Complex.I) * ub +
        (((2 * π * ξ b : ℝ) : ℂ) * Complex.I) * ua + uab‖ ≤
        (4 * π ^ 2 * (1 + ‖ξ‖) ^ 2) * ‖u0‖ + (2 * π * (1 + ‖ξ‖)) * ‖ub‖ +
        (2 * π * (1 + ‖ξ‖)) * ‖ua‖ + ‖uab‖ := by
      refine (norm_add4_le _ _ _ _).trans ?_
      linarith
    have hsq : ‖((((2 * π * ξ b : ℝ) : ℂ) * Complex.I) * (((2 * π * ξ a : ℝ) : ℂ) * Complex.I)) * u0 +
        (((2 * π * ξ a : ℝ) : ℂ) * Complex.I) * ub +
        (((2 * π * ξ b : ℝ) : ℂ) * Complex.I) * ua + uab‖ ^ 2 ≤
        4 * (((4 * π ^ 2 * (1 + ‖ξ‖) ^ 2) ^ 2 * ‖u0‖ ^ 2 + (2 * π * (1 + ‖ξ‖)) ^ 2 * ‖ub‖ ^ 2) +
          ((2 * π * (1 + ‖ξ‖)) ^ 2 * ‖ua‖ ^ 2 + ‖uab‖ ^ 2)) := by
      set r1 := (4 * π ^ 2 * (1 + ‖ξ‖) ^ 2) * ‖u0‖
      set r2 := (2 * π * (1 + ‖ξ‖)) * ‖ub‖
      set r3 := (2 * π * (1 + ‖ξ‖)) * ‖ua‖
      set r4 := ‖uab‖
      have h1 : ‖((((2 * π * ξ b : ℝ) : ℂ) * Complex.I) * (((2 * π * ξ a : ℝ) : ℂ) * Complex.I)) * u0 +
          (((2 * π * ξ a : ℝ) : ℂ) * Complex.I) * ub +
          (((2 * π * ξ b : ℝ) : ℂ) * Complex.I) * ua + uab‖ ^ 2 ≤ (r1 + r2 + r3 + r4) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hcs4 : (r1 + r2 + r3 + r4) ^ 2 ≤ 4 * (r1 ^ 2 + r2 ^ 2 + r3 ^ 2 + r4 ^ 2) := by
        nlinarith [sq_nonneg (r1 - r2), sq_nonneg (r1 - r3), sq_nonneg (r1 - r4),
          sq_nonneg (r2 - r3), sq_nonneg (r2 - r4), sq_nonneg (r3 - r4)]
      have hr_eq : r1 ^ 2 + r2 ^ 2 + r3 ^ 2 + r4 ^ 2 =
          ((4 * π ^ 2 * (1 + ‖ξ‖) ^ 2) ^ 2 * ‖u0‖ ^ 2 + (2 * π * (1 + ‖ξ‖)) ^ 2 * ‖ub‖ ^ 2) +
          ((2 * π * (1 + ‖ξ‖)) ^ 2 * ‖ua‖ ^ 2 + ‖uab‖ ^ 2) := by
        dsimp only [r1, r2, r3, r4]; ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg ‖𝓕 gS ξ‖)
    linarith
  have hu0b_int : Integrable (fun X : EuclVec =>
      (4 * π ^ 2 * (1 + ‖ξ‖) ^ 2) ^ 2 *
        ‖(radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] fℂ) X‖ ^ 2 +
      (2 * π * (1 + ‖ξ‖)) ^ 2 *
        ‖(radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] pderivE b fℂ) X‖ ^ 2) volume :=
    (hu0_int.const_mul _).add (hub_int.const_mul _)
  have huaab_int : Integrable (fun X : EuclVec =>
      (2 * π * (1 + ‖ξ‖)) ^ 2 *
        ‖(radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] pderivE a fℂ) X‖ ^ 2 +
      ‖(radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume]
        pderivE b (pderivE a fℂ)) X‖ ^ 2) volume :=
    (hua_int.const_mul _).add huab_int
  have hdom_int : Integrable (fun X : EuclVec => (4 * ‖𝓕 gS ξ‖ ^ 2) *
      (((4 * π ^ 2 * (1 + ‖ξ‖) ^ 2) ^ 2 *
          ‖(radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] fℂ) X‖ ^ 2 +
        (2 * π * (1 + ‖ξ‖)) ^ 2 *
          ‖(radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] pderivE b fℂ) X‖ ^ 2) +
       ((2 * π * (1 + ‖ξ‖)) ^ 2 *
          ‖(radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] pderivE a fℂ) X‖ ^ 2 +
        ‖(radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume]
          pderivE b (pderivE a fℂ)) X‖ ^ 2))) volume :=
    (hu0b_int.add huaab_int).const_mul _
  have hmono := integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) hdom_int
    (Eventually.of_forall hpt)
  rw [integral_const_mul,
      integral_add hu0b_int huaab_int,
      integral_add (hu0_int.const_mul _) (hub_int.const_mul _),
      integral_add (hua_int.const_mul _) huab_int,
      integral_const_mul, integral_const_mul, integral_const_mul] at hmono
  rw [integral_norm_sq_toComplexE f] at hI0 hIa hIb hIab
  have h1le : (1 : ℝ) ≤ 1 + ‖ξ‖ := by linarith [norm_nonneg ξ]
  have hpow4_8 : (1 + ‖ξ‖) ^ 4 ≤ (1 + ‖ξ‖) ^ 8 :=
    pow_le_pow_right₀ h1le (by norm_num : 4 ≤ 8)
  have hpow6_8 : (1 + ‖ξ‖) ^ 6 ≤ (1 + ‖ξ‖) ^ 8 :=
    pow_le_pow_right₀ h1le (by norm_num : 6 ≤ 8)
  have hA : (4 * π ^ 2 * (1 + ‖ξ‖) ^ 2) ^ 2 *
        ∫ X : EuclVec, ‖(radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] fℂ) X‖ ^ 2 ≤
      (4 * π ^ 2 * C_ang2 m) ^ 2 * (1 + ‖ξ‖) ^ 8 * ‖embedL2B f‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hI0 (sq_nonneg (4 * π ^ 2 * (1 + ‖ξ‖) ^ 2))
    linarith [show (4 * π ^ 2 * (1 + ‖ξ‖) ^ 2) ^ 2 * ((C_ang2 m * (1 + ‖ξ‖) ^ 2) ^ 2 * ‖embedL2B f‖ ^ 2) =
        (4 * π ^ 2 * C_ang2 m) ^ 2 * (1 + ‖ξ‖) ^ 8 * ‖embedL2B f‖ ^ 2 by ring]
  have hB : (2 * π * (1 + ‖ξ‖)) ^ 2 *
        ∫ X : EuclVec, ‖(radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] pderivE b fℂ) X‖ ^ 2 ≤
      (4 * π ^ 2 * C_ang2 m) ^ 2 * (1 + ‖ξ‖) ^ 8 * ‖embedL2B f‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hIb (sq_nonneg (2 * π * (1 + ‖ξ‖)))
    have h2 : (2 * π * (1 + ‖ξ‖)) ^ 2 * ((2 * π * (C_ang2 m * (1 + ‖ξ‖) ^ 2)) ^ 2 * ‖embedL2B f‖ ^ 2) =
        (4 * π ^ 2 * C_ang2 m) ^ 2 * (1 + ‖ξ‖) ^ 6 * ‖embedL2B f‖ ^ 2 := by ring
    rw [h2] at h1
    have : 0 ≤ (4 * π ^ 2 * C_ang2 m) ^ 2 * ‖embedL2B f‖ ^ 2 := by positivity
    nlinarith
  have hC : (2 * π * (1 + ‖ξ‖)) ^ 2 *
        ∫ X : EuclVec, ‖(radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] pderivE a fℂ) X‖ ^ 2 ≤
      (4 * π ^ 2 * C_ang2 m) ^ 2 * (1 + ‖ξ‖) ^ 8 * ‖embedL2B f‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hIa (sq_nonneg (2 * π * (1 + ‖ξ‖)))
    have h2 : (2 * π * (1 + ‖ξ‖)) ^ 2 * ((2 * π * (C_ang2 m * (1 + ‖ξ‖) ^ 2)) ^ 2 * ‖embedL2B f‖ ^ 2) =
        (4 * π ^ 2 * C_ang2 m) ^ 2 * (1 + ‖ξ‖) ^ 6 * ‖embedL2B f‖ ^ 2 := by ring
    rw [h2] at h1
    have : 0 ≤ (4 * π ^ 2 * C_ang2 m) ^ 2 * ‖embedL2B f‖ ^ 2 := by positivity
    nlinarith
  have hD : ∫ X : EuclVec, ‖(radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume]
        pderivE b (pderivE a fℂ)) X‖ ^ 2 ≤
      (4 * π ^ 2 * C_ang2 m) ^ 2 * (1 + ‖ξ‖) ^ 8 * ‖embedL2B f‖ ^ 2 := by
    refine hIab.trans ?_
    have hfac : (4 * π ^ 2 * (C_ang2 m * (1 + ‖ξ‖) ^ 2)) ^ 2 =
        (4 * π ^ 2 * C_ang2 m) ^ 2 * (1 + ‖ξ‖) ^ 4 := by ring
    rw [hfac]
    have : 0 ≤ (4 * π ^ 2 * C_ang2 m) ^ 2 * ‖embedL2B f‖ ^ 2 := by positivity
    nlinarith
  have hsum :
      (((4 * π ^ 2 * (1 + ‖ξ‖) ^ 2) ^ 2 *
          ∫ X : EuclVec, ‖(radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] fℂ) X‖ ^ 2) +
        ((2 * π * (1 + ‖ξ‖)) ^ 2 *
          ∫ X : EuclVec, ‖(radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] pderivE b fℂ) X‖ ^ 2)) +
      (((2 * π * (1 + ‖ξ‖)) ^ 2 *
          ∫ X : EuclVec, ‖(radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] pderivE a fℂ) X‖ ^ 2) +
        (∫ X : EuclVec, ‖(radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume]
          pderivE b (pderivE a fℂ)) X‖ ^ 2)) ≤
      4 * (4 * π ^ 2 * C_ang2 m) ^ 2 * (1 + ‖ξ‖) ^ 8 * ‖embedL2B f‖ ^ 2 := by linarith
  have := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 4 * ‖𝓕 gS ξ‖ ^ 2)
  linarith

private lemma sliceTermD2_CS_X (gS : 𝓢(EuclVec, ℂ)) (i k a b : Fin 3) (p m : ℕ)
    {fℂ : EuclVec → ℂ} (hf_cd : ContDiff ℝ ∞ fℂ) (hf_cs : HasCompactSupport fℂ) (X : EuclVec) :
    ‖∫ ξ : EuclVec, sliceTermD2 gS i k p m fℂ a b ξ X‖ ^ 2 ≤
      W_inv * ∫ ξ : EuclVec, (1 + ‖ξ‖) ^ 6 * ‖sliceTermD2 gS i k p m fℂ a b ξ X‖ ^ 2 := by
  obtain ⟨M0, hM0⟩ := hf_cs.exists_bound_of_continuous hf_cd.continuous
  have hM0_nn : 0 ≤ M0 := (norm_nonneg (fℂ 0)).trans (hM0 0)
  obtain ⟨Ma, hMa⟩ := (hasCompactSupport_pderivE a hf_cs).exists_bound_of_continuous
    (contDiff_pderivE a hf_cd).continuous
  obtain ⟨Mb, hMb⟩ := (hasCompactSupport_pderivE b hf_cs).exists_bound_of_continuous
    (contDiff_pderivE b hf_cd).continuous
  obtain ⟨Mab, hMab⟩ := (hasCompactSupport_pderivE b (hasCompactSupport_pderivE a hf_cs)).exists_bound_of_continuous
    (contDiff_pderivE b (contDiff_pderivE a hf_cd)).continuous
  have hMa_nn : 0 ≤ Ma := (norm_nonneg (pderivE a fℂ 0)).trans (hMa 0)
  have hMb_nn : 0 ≤ Mb := (norm_nonneg (pderivE b fℂ 0)).trans (hMb 0)
  have hMab_nn : 0 ≤ Mab := (norm_nonneg (pderivE b (pderivE a fℂ) 0)).trans (hMab 0)
  set Ck : ℝ := 12 * π * (3 : ℝ) ^ p * (2 : ℝ) ^ (m + 1)
  set K2 : ℝ := 4 * π ^ 2 * Ck * M0 + 2 * π * Ck * (Ma + Mb) + Ck * Mab
  have hCk_nn : 0 ≤ Ck := by positivity
  have hK2_nn : 0 ≤ K2 := by positivity
  have hpt_le : ∀ ξ : EuclVec, ‖sliceTermD2 gS i k p m fℂ a b ξ X‖ ≤
      K2 * (1 + ‖ξ‖) ^ 2 * ‖𝓕 gS ξ‖ := fun ξ => by
    dsimp only [sliceTermD2]
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hξd : ∀ d : Fin 3, ‖(((2 * π * ξ d : ℝ) : ℂ) * Complex.I)‖ ≤ 2 * π * ‖ξ‖ := fun d => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
          abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      gcongr; exact norm_apply_le_norm_euclVec ξ d
    have ht1 : ‖((((2 * π * ξ b : ℝ) : ℂ) * Complex.I) * (((2 * π * ξ a : ℝ) : ℂ) * Complex.I)) *
        (radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] fℂ) X‖ ≤
        4 * π ^ 2 * ‖ξ‖ ^ 2 * (Ck * M0) := by
      rw [norm_mul, norm_mul]
      have h12 := mul_le_mul (hξd b) (hξd a) (norm_nonneg _) (by positivity)
      have h123 := mul_le_mul h12 (norm_conv_angProfile_le p m i k hM0_nn hM0 ξ X)
        (norm_nonneg _) (by positivity)
      linarith [show 2 * π * ‖ξ‖ * (2 * π * ‖ξ‖) * (Ck * M0) = 4 * π ^ 2 * ‖ξ‖ ^ 2 * (Ck * M0) by ring]
    have ht2 : ‖(((2 * π * ξ a : ℝ) : ℂ) * Complex.I) *
        (radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] pderivE b fℂ) X‖ ≤
        2 * π * ‖ξ‖ * (Ck * Mb) := by
      rw [norm_mul]
      exact mul_le_mul (hξd a) (norm_conv_angProfile_le p m i k hMb_nn hMb ξ X)
        (norm_nonneg _) (by positivity)
    have ht3 : ‖(((2 * π * ξ b : ℝ) : ℂ) * Complex.I) *
        (radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] pderivE a fℂ) X‖ ≤
        2 * π * ‖ξ‖ * (Ck * Ma) := by
      rw [norm_mul]
      exact mul_le_mul (hξd b) (norm_conv_angProfile_le p m i k hMa_nn hMa ξ X)
        (norm_nonneg _) (by positivity)
    have ht4 : ‖(radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume]
        pderivE b (pderivE a fℂ)) X‖ ≤ Ck * Mab :=
      norm_conv_angProfile_le p m i k hMab_nn hMab ξ X
    have hsum : ‖((((2 * π * ξ b : ℝ) : ℂ) * Complex.I) * (((2 * π * ξ a : ℝ) : ℂ) * Complex.I)) *
          (radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] fℂ) X +
        (((2 * π * ξ a : ℝ) : ℂ) * Complex.I) *
          (radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] pderivE b fℂ) X +
        (((2 * π * ξ b : ℝ) : ℂ) * Complex.I) *
          (radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] pderivE a fℂ) X +
        (radKernel p (angProfile i k m ξ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume]
          pderivE b (pderivE a fℂ)) X‖ ≤
        4 * π ^ 2 * ‖ξ‖ ^ 2 * (Ck * M0) + 2 * π * ‖ξ‖ * (Ck * Mb) +
          2 * π * ‖ξ‖ * (Ck * Ma) + Ck * Mab := by
      refine (norm_add4_le _ _ _ _).trans ?_
      linarith
    have hpoly : 4 * π ^ 2 * ‖ξ‖ ^ 2 * (Ck * M0) + 2 * π * ‖ξ‖ * (Ck * Mb) +
        2 * π * ‖ξ‖ * (Ck * Ma) + Ck * Mab ≤ K2 * (1 + ‖ξ‖) ^ 2 := by
      dsimp only [K2]
      have h0 : 0 ≤ 4 * π ^ 2 * Ck * M0 := by positivity
      have h1 : 0 ≤ 2 * π * Ck * (Ma + Mb) := by positivity
      have h2 : 0 ≤ Ck * Mab := by positivity
      nlinarith [norm_nonneg ξ, sq_nonneg ‖ξ‖]
    calc ‖𝓕 gS ξ‖ * _ ≤ ‖𝓕 gS ξ‖ * (K2 * (1 + ‖ξ‖) ^ 2) :=
          mul_le_mul_of_nonneg_left (hsum.trans hpoly) (norm_nonneg _)
      _ = _ := by ring
  have hcont_ξ : Continuous (fun ξ : EuclVec => sliceTermD2 gS i k p m fℂ a b ξ X) := by
    have hc0 := continuous_conv_angProfile_snd p m i k hf_cd.continuous hf_cs X
    have hca := continuous_conv_angProfile_snd p m i k (contDiff_pderivE a hf_cd).continuous
      (hasCompactSupport_pderivE a hf_cs) X
    have hcb := continuous_conv_angProfile_snd p m i k (contDiff_pderivE b hf_cd).continuous
      (hasCompactSupport_pderivE b hf_cs) X
    have hcab := continuous_conv_angProfile_snd p m i k
      (contDiff_pderivE b (contDiff_pderivE a hf_cd)).continuous
      (hasCompactSupport_pderivE b (hasCompactSupport_pderivE a hf_cs)) X
    have hξa : Continuous (fun ξ : EuclVec => (((2 * π * ξ a : ℝ) : ℂ) * Complex.I)) :=
      (Complex.continuous_ofReal.comp (continuous_const.mul (contDiff_euclCoord_real a).continuous)).mul
        continuous_const
    have hξb : Continuous (fun ξ : EuclVec => (((2 * π * ξ b : ℝ) : ℂ) * Complex.I)) :=
      (Complex.continuous_ofReal.comp (continuous_const.mul (contDiff_euclCoord_real b).continuous)).mul
        continuous_const
    unfold sliceTermD2
    exact ((𝓕 gS).continuous.mul (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_inner.comp ((continuous_const (y := X)).prodMk continuous_id)))).mul
        continuous_const))).mul
      (((((hξb.mul hξa).mul hc0).add (hξa.mul hcb)).add (hξb.mul hca)).add hcab)
  have hF1_int : Integrable (fun ξ : EuclVec => sliceTermD2 gS i k p m fℂ a b ξ X) volume := by
    have hdom := (schwartz_integrable_one_add_norm_pow_mul (𝓕 gS) 2).const_mul K2
    refine hdom.mono' hcont_ξ.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
    refine (hpt_le ξ).trans (le_of_eq ?_); ring
  have hF2_int : Integrable (fun ξ : EuclVec =>
      (1 + ‖ξ‖) ^ 6 * ‖sliceTermD2 gS i k p m fℂ a b ξ X‖ ^ 2) volume := by
    have hdom := (schwartz_integrable_one_add_norm_pow_mul_sq (𝓕 gS) 10).const_mul (K2 ^ 2)
    refine hdom.mono' (((continuous_const.add continuous_norm).pow 6).mul
      (hcont_ξ.norm.pow 2)).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hpt_le ξ) 2
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ (1 + ‖ξ‖) ^ 6)
    linarith [show (1 + ‖ξ‖) ^ 6 * (K2 * (1 + ‖ξ‖) ^ 2 * ‖𝓕 gS ξ‖) ^ 2 =
        K2 ^ 2 * ((1 + ‖ξ‖) ^ 10 * ‖𝓕 gS ξ‖ ^ 2) by ring]
  exact sq_norm_integral_le_invWeight hF1_int hF2_int

theorem integral_sq_pderiv2_sliceOp_le {g : Vec 3 → ℝ} (hg_cd : ContDiff ℝ ∞ g)
    (hg_cs : HasCompactSupport g) (i k a b : Fin 3) {p : ℕ} (hp1 : 1 ≤ p) (hp3 : p ≤ 3) (m : ℕ)
    (f : CcInfB ℝ) :
    ∫ x in unitBall, (pderiv b (pderiv a (sliceOp g i k p m f.1)) x) ^ 2 ≤
      C_slice2 ((toComplexE_hasCompactSupport hg_cs).toSchwartzMap (toComplexE_contDiff hg_cd)) m *
        ‖embedL2B f‖ ^ 2 := by
  let gS : 𝓢(EuclVec, ℂ) := (toComplexE_hasCompactSupport hg_cs).toSchwartzMap (toComplexE_contDiff hg_cd)
  let fℂ : EuclVec → ℂ := toComplexE f.1
  have hf_cd : ContDiff ℝ ∞ fℂ := toComplexE_contDiff f.2.1
  have hf_cs : HasCompactSupport fℂ := toComplexE_hasCompactSupport f.2.2.1
  let S : EuclVec → ℂ := fun Y => ∫ ξ : EuclVec, sliceTerm gS i k p m fℂ ξ Y
  have hagree1 : ∀ X ∈ Metric.ball (0 : EuclVec) 1,
      pderivE a (toComplexE (sliceOp g i k p m f.1)) X = pderivE a S X := fun X hX => by
    have hev : toComplexE (sliceOp g i k p m f.1) =ᶠ[𝓝 X] S := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hX] with Y hY
      have hyB : ofE3 Y ∈ unitBall := by rwa [← ofE3_preimage_unitBall] at hY
      simpa [toComplexE, S, gS, fℂ] using sliceOp_eq_integral_sliceTerm hg_cd hg_cs i k p m f hyB
    unfold pderivE; rw [hev.fderiv_eq]
  have hagree2 : ∀ X ∈ Metric.ball (0 : EuclVec) 1,
      pderivE b (pderivE a (toComplexE (sliceOp g i k p m f.1))) X = pderivE b (pderivE a S) X := fun X hX => by
    have hev : pderivE a (toComplexE (sliceOp g i k p m f.1)) =ᶠ[𝓝 X] pderivE a S := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hX] with Y hY
      exact hagree1 Y hY
    change (fderiv ℝ (pderivE a (toComplexE (sliceOp g i k p m f.1))) X) (e3 b) =
        (fderiv ℝ (pderivE a S) X) (e3 b)
    rw [hev.fderiv_eq]
  have hLHS : ∫ x in unitBall, (pderiv b (pderiv a (sliceOp g i k p m f.1)) x) ^ 2 =
      ∫ X in Metric.ball (0 : EuclVec) 1, ‖∫ ξ : EuclVec, sliceTermD2 gS i k p m fℂ a b ξ X‖ ^ 2 := by
    have htr := (ofE3_measurePreserving.restrict_preimage unitBall_measurableSet).integral_comp
      ofE3.toHomeomorph.measurableEmbedding
      (fun x : Vec 3 => (pderiv b (pderiv a (sliceOp g i k p m f.1)) x) ^ 2)
    rw [ofE3_preimage_unitBall] at htr
    rw [← htr]
    refine setIntegral_congr_fun measurableSet_ball fun X hX => ?_
    rw [← pderivE2_integral_sliceTerm gS i k p m hf_cd hf_cs a b X, ← hagree2 X hX,
        pderivE2_toComplexE (sliceOp_contDiff hg_cd f.2.1 i k p m) a b X,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hLHS]
  have hslice_X : ∀ ξ : EuclVec,
      ∫ X : EuclVec, ‖sliceTermD2 gS i k p m fℂ a b ξ X‖ ^ 2 ≤
        (16 * (4 * π ^ 2 * C_ang2 m) ^ 2) * (1 + ‖ξ‖) ^ 8 * ‖𝓕 gS ξ‖ ^ 2 * ‖embedL2B f‖ ^ 2 :=
    fun ξ => sliceTermD2_L2_X_le gS i k a b hp1 hp3 m f ξ
  have hD2_joint_cont : Continuous (fun q : EuclVec × EuclVec =>
      (1 + ‖q.2‖) ^ 6 * ‖sliceTermD2 gS i k p m fℂ a b q.2 q.1‖ ^ 2) := by
    have hc0 := continuous_conv_angProfile p m i k hf_cd.continuous hf_cs
    have hca := continuous_conv_angProfile p m i k (contDiff_pderivE a hf_cd).continuous
      (hasCompactSupport_pderivE a hf_cs)
    have hcb := continuous_conv_angProfile p m i k (contDiff_pderivE b hf_cd).continuous
      (hasCompactSupport_pderivE b hf_cs)
    have hcab := continuous_conv_angProfile p m i k
      (contDiff_pderivE b (contDiff_pderivE a hf_cd)).continuous
      (hasCompactSupport_pderivE b (hasCompactSupport_pderivE a hf_cs))
    have hξa : Continuous (fun q : EuclVec × EuclVec => (((2 * π * q.2 a : ℝ) : ℂ) * Complex.I)) :=
      (Complex.continuous_ofReal.comp (continuous_const.mul
        ((contDiff_euclCoord_real a).continuous.comp continuous_snd))).mul continuous_const
    have hξb : Continuous (fun q : EuclVec × EuclVec => (((2 * π * q.2 b : ℝ) : ℂ) * Complex.I)) :=
      (Complex.continuous_ofReal.comp (continuous_const.mul
        ((contDiff_euclCoord_real b).continuous.comp continuous_snd))).mul continuous_const
    have hterm : Continuous (fun q : EuclVec × EuclVec => sliceTermD2 gS i k p m fℂ a b q.2 q.1) := by
      dsimp only [sliceTermD2]
      exact (((𝓕 gS).continuous.comp continuous_snd).mul (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_inner)).mul continuous_const))).mul
        (((((hξb.mul hξa).mul hc0).add (hξa.mul hcb)).add (hξb.mul hca)).add hcab)
    exact ((continuous_const.add (continuous_norm.comp continuous_snd)).pow 6).mul (hterm.norm.pow 2)
  have hD2_prod : Integrable (fun q : EuclVec × EuclVec =>
      (1 + ‖q.2‖) ^ 6 * ‖sliceTermD2 gS i k p m fℂ a b q.2 q.1‖ ^ 2) (volume.prod volume) := by
    rw [integrable_prod_iff' hD2_joint_cont.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun ξ => ?_, ?_⟩
    · have hK_cs := radKernel_hasCompactSupport p (angProfile i k m ξ)
      have hcs_s : HasCompactSupport (fun X : EuclVec =>
          (1 + ‖ξ‖) ^ 6 * ‖sliceTermD2 gS i k p m fℂ a b ξ X‖ ^ 2) := by
        have hs0 := hK_cs.convolution (μ := volume) (ContinuousLinearMap.mul ℝ ℂ) hf_cs
        have hsa := hK_cs.convolution (μ := volume) (ContinuousLinearMap.mul ℝ ℂ) (hasCompactSupport_pderivE a hf_cs)
        have hsb := hK_cs.convolution (μ := volume) (ContinuousLinearMap.mul ℝ ℂ) (hasCompactSupport_pderivE b hf_cs)
        have hsab := hK_cs.convolution (μ := volume) (ContinuousLinearMap.mul ℝ ℂ)
          (hasCompactSupport_pderivE b (hasCompactSupport_pderivE a hf_cs))
        refine HasCompactSupport.of_support_subset_isCompact (((hs0.union hsb).union hsa).union hsab) fun X hX => ?_
        by_contra hnot
        simp only [Set.mem_union, not_or] at hnot
        have h0 := image_eq_zero_of_notMem_tsupport hnot.1.1.1
        have hb := image_eq_zero_of_notMem_tsupport hnot.1.1.2
        have ha := image_eq_zero_of_notMem_tsupport hnot.1.2
        have hab := image_eq_zero_of_notMem_tsupport hnot.2
        exact hX (by simp [sliceTermD2, h0, hb, ha, hab])
      exact (hD2_joint_cont.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport hcs_s
    · have hdom_ξ : Integrable (fun ξ : EuclVec =>
          ((16 * (4 * π ^ 2 * C_ang2 m) ^ 2) * ‖embedL2B f‖ ^ 2) * ((1 + ‖ξ‖) ^ 14 * ‖𝓕 gS ξ‖ ^ 2)) volume :=
        (schwartz_integrable_one_add_norm_pow_mul_sq (𝓕 gS) 14).const_mul _
      refine hdom_ξ.mono' hD2_joint_cont.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
        (Eventually.of_forall fun ξ => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => by positivity)]
      have heq_norm : (∫ X : EuclVec, ‖(1 + ‖ξ‖) ^ 6 * ‖sliceTermD2 gS i k p m fℂ a b ξ X‖ ^ 2‖) =
          (1 + ‖ξ‖) ^ 6 * ∫ X : EuclVec, ‖sliceTermD2 gS i k p m fℂ a b ξ X‖ ^ 2 := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun X => Real.norm_of_nonneg (by positivity))
      rw [heq_norm]
      have hmul := mul_le_mul_of_nonneg_left (hslice_X ξ) (by positivity : (0 : ℝ) ≤ (1 + ‖ξ‖) ^ 6)
      linarith [show (1 + ‖ξ‖) ^ 6 * ((16 * (4 * π ^ 2 * C_ang2 m) ^ 2) * (1 + ‖ξ‖) ^ 8 * ‖𝓕 gS ξ‖ ^ 2 *
          ‖embedL2B f‖ ^ 2) = (16 * (4 * π ^ 2 * C_ang2 m) ^ 2) * ‖embedL2B f‖ ^ 2 *
          ((1 + ‖ξ‖) ^ 14 * ‖𝓕 gS ξ‖ ^ 2) by ring]
  have hCS_X : ∀ X : EuclVec,
      ‖∫ ξ : EuclVec, sliceTermD2 gS i k p m fℂ a b ξ X‖ ^ 2 ≤
        W_inv * ∫ ξ : EuclVec, (1 + ‖ξ‖) ^ 6 * ‖sliceTermD2 gS i k p m fℂ a b ξ X‖ ^ 2 :=
    fun X => sliceTermD2_CS_X gS i k a b p m hf_cd hf_cs X
  have hRHS_int : Integrable (fun X : EuclVec =>
      W_inv * ∫ ξ : EuclVec, (1 + ‖ξ‖) ^ 6 * ‖sliceTermD2 gS i k p m fℂ a b ξ X‖ ^ 2) volume :=
    hD2_prod.integral_prod_left.const_mul W_inv
  have hLHS_intOn : IntegrableOn (fun X : EuclVec =>
      ‖∫ ξ : EuclVec, sliceTermD2 gS i k p m fℂ a b ξ X‖ ^ 2) (Metric.ball (0 : EuclVec) 1) volume := by
    refine hRHS_int.integrableOn.mono' ?_ (Eventually.of_forall fun X => ?_)
    · have hcont : Continuous (fun X : EuclVec =>
          ‖pderivE b (pderivE a (toComplexE (sliceOp g i k p m f.1))) X‖ ^ 2) :=
        (contDiff_pderivE b (contDiff_pderivE a
          (toComplexE_contDiff (sliceOp_contDiff hg_cd f.2.1 i k p m)))).continuous.norm.pow 2
      refine hcont.aestronglyMeasurable.restrict.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with X hX
      rw [hagree2 X hX, pderivE2_integral_sliceTerm gS i k p m hf_cd hf_cs a b X]
    · rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hCS_X X
  calc
    ∫ X in Metric.ball (0 : EuclVec) 1, ‖∫ ξ : EuclVec, sliceTermD2 gS i k p m fℂ a b ξ X‖ ^ 2
        ≤ ∫ X in Metric.ball (0 : EuclVec) 1,
            W_inv * ∫ ξ : EuclVec, (1 + ‖ξ‖) ^ 6 * ‖sliceTermD2 gS i k p m fℂ a b ξ X‖ ^ 2 :=
          setIntegral_mono_on hLHS_intOn hRHS_int.integrableOn measurableSet_ball fun X _ => hCS_X X
    _ ≤ ∫ X : EuclVec, W_inv * ∫ ξ : EuclVec, (1 + ‖ξ‖) ^ 6 * ‖sliceTermD2 gS i k p m fℂ a b ξ X‖ ^ 2 :=
          setIntegral_le_integral hRHS_int (Eventually.of_forall fun _ =>
            mul_nonneg W_inv_pos.le (integral_nonneg fun _ => by positivity))
    _ = W_inv * ∫ ξ : EuclVec, ∫ X : EuclVec, (1 + ‖ξ‖) ^ 6 * ‖sliceTermD2 gS i k p m fℂ a b ξ X‖ ^ 2 := by
          rw [integral_const_mul, ← integral_prod _ hD2_prod, integral_prod_symm _ hD2_prod]
    _ ≤ W_inv * ∫ ξ : EuclVec,
          ((16 * (4 * π ^ 2 * C_ang2 m) ^ 2) * ‖embedL2B f‖ ^ 2) * ((1 + ‖ξ‖) ^ 14 * ‖𝓕 gS ξ‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left (integral_mono hD2_prod.integral_prod_right
            ((schwartz_integrable_one_add_norm_pow_mul_sq (𝓕 gS) 14).const_mul _) fun ξ => ?_) W_inv_pos.le
          rw [integral_const_mul]
          have hmul := mul_le_mul_of_nonneg_left (hslice_X ξ) (by positivity : (0 : ℝ) ≤ (1 + ‖ξ‖) ^ 6)
          linarith [show (1 + ‖ξ‖) ^ 6 * ((16 * (4 * π ^ 2 * C_ang2 m) ^ 2) * (1 + ‖ξ‖) ^ 8 * ‖𝓕 gS ξ‖ ^ 2 *
              ‖embedL2B f‖ ^ 2) = (16 * (4 * π ^ 2 * C_ang2 m) ^ 2) * ‖embedL2B f‖ ^ 2 *
              ((1 + ‖ξ‖) ^ 14 * ‖𝓕 gS ξ‖ ^ 2) by ring]
    _ = (W_inv * (16 * (4 * π ^ 2 * C_ang2 m) ^ 2) *
          ∫ ξ : EuclVec, (1 + ‖ξ‖) ^ 14 * ‖𝓕 gS ξ‖ ^ 2) * ‖embedL2B f‖ ^ 2 := by
          rw [integral_const_mul]; ring
    _ ≤ C_slice2 gS m * ‖embedL2B f‖ ^ 2 := by
          unfold C_slice2; nlinarith [sq_nonneg ‖embedL2B f‖]

def etaSchwartz : 𝓢(EuclVec, ℂ) :=
  (toComplexE_hasCompactSupport bumpEta_hasCompactSupport).toSchwartzMap
    (toComplexE_contDiff bumpEta_contDiff)

def dEtaSchwartz (j : Fin 3) : 𝓢(EuclVec, ℂ) :=
  (toComplexE_hasCompactSupport (hasCompactSupport_pderiv j bumpEta_hasCompactSupport)).toSchwartzMap
    (toComplexE_contDiff (pderiv_contDiff j bumpEta_contDiff))

lemma bogH_entry_eq_sliceOp (ρ : CcInfB ℝ) (i j : Fin 3) (x : Vec 3) :
    ((bogH ρ).1 x).val i j =
      sliceOp bumpEta i j 1 2 ρ.1 x +
      2 * sliceOp bumpEta i j 2 1 ρ.1 x +
      sliceOp bumpEta i j 3 0 ρ.1 x := by
  change ∫ q in bogBox, bogHIntegrand ρ.1 i j x q = _
  unfold sliceOp
  have hint : ∀ p m : ℕ, IntegrableOn (fun q : Vec 4 =>
      (q 0) ^ p * Real.sin (q 1) * sphDir (q 1) (q 2) i * sphDir (q 1) (q 2) j * (q 3) ^ m *
        bumpEta (x + q 3 • sphDir (q 1) (q 2)) * ρ.1 (x - q 0 • sphDir (q 1) (q 2))) bogBox volume :=
    fun p m => integrableOn_bogBox_of_continuous
      ((sliceOp_integrand_contDiff bumpEta_contDiff ρ.2.1 i j p m).continuous.comp
        (continuous_const.prodMk continuous_id))
  have h12 : IntegrableOn (fun q : Vec 4 =>
      (q 0) ^ 1 * Real.sin (q 1) * sphDir (q 1) (q 2) i * sphDir (q 1) (q 2) j * (q 3) ^ 2 *
        bumpEta (x + q 3 • sphDir (q 1) (q 2)) * ρ.1 (x - q 0 • sphDir (q 1) (q 2)) +
      2 * ((q 0) ^ 2 * Real.sin (q 1) * sphDir (q 1) (q 2) i * sphDir (q 1) (q 2) j * (q 3) ^ 1 *
        bumpEta (x + q 3 • sphDir (q 1) (q 2)) * ρ.1 (x - q 0 • sphDir (q 1) (q 2)))) bogBox volume :=
    (hint 1 2).add ((hint 2 1).const_mul 2)
  rw [← integral_const_mul, ← integral_add (hint 1 2) ((hint 2 1).const_mul 2),
      ← integral_add h12 (hint 3 0)]
  refine setIntegral_congr_fun bogBox_measurableSet fun q _ => ?_
  dsimp only [bogHIntegrand]; ring

def C_bogH_hom : ℝ :=
  Real.sqrt (81 * (3 * (C_slice2 etaSchwartz 2 + 4 * C_slice2 etaSchwartz 1 + C_slice2 etaSchwartz 0)))

lemma C_bogH_hom_pos : 0 < C_bogH_hom := by
  unfold C_bogH_hom
  have h2 := C_slice2_pos etaSchwartz 2
  have h1 := C_slice2_pos etaSchwartz 1
  have h0 := C_slice2_pos etaSchwartz 0
  exact Real.sqrt_pos.mpr (by positivity)

lemma bogH_homNorm_le (ρ : CcInfB ℝ) :
    H02.homNorm (embedH02 (bogH ρ)) ≤ C_bogH_hom * ‖embedL2B ρ‖ := by
  have hsq : (H02.homNorm (embedH02 (bogH ρ))) ^ 2 ≤ (C_bogH_hom * ‖embedL2B ρ‖) ^ 2 := by
    rw [H02.homNorm, H2Space.homNorm_sq, mul_pow]
    have hCsq : C_bogH_hom ^ 2 =
        81 * (3 * (C_slice2 etaSchwartz 2 + 4 * C_slice2 etaSchwartz 1 + C_slice2 etaSchwartz 0)) := by
      unfold C_bogH_hom
      have h2 := C_slice2_pos etaSchwartz 2
      have h1 := C_slice2_pos etaSchwartz 1
      have h0 := C_slice2_pos etaSchwartz 0
      exact Real.sq_sqrt (by positivity)
    rw [hCsq]
    have hterm : ∀ a b : Fin 3,
        ‖(embedH02 (bogH ρ)).1.d2 a b‖ ^ 2 ≤
          9 * (3 * (C_slice2 etaSchwartz 2 + 4 * C_slice2 etaSchwartz 1 + C_slice2 etaSchwartz 0)) *
            ‖embedL2B ρ‖ ^ 2 := fun a b => by
      let u := pderivCcInfB b (pderivCcInfB a (bogH ρ))
      have hnorm_u : ‖(embedH02 (bogH ρ)).1.d2 a b‖ ^ 2 = ∫ x in unitBall, ‖u.1 x‖ ^ 2 := by
        change ‖embedL2R3 u‖ ^ 2 = _
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have h1 : ∫ x : Vec 3, ⟪(embedL2R3 u : Vec 3 → Sym2Tensor) x, (embedL2R3 u : Vec 3 → Sym2Tensor) x⟫ =
            ∫ x : Vec 3, ‖u.1 x‖ ^ 2 :=
          integral_congr_ae ((embedL2R3_coeFn u).mono fun x hx => by
            dsimp only; rw [hx, real_inner_self_eq_norm_sq])
        rw [h1, ← integral_indicator unitBall_measurableSet]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        by_cases hm : x ∈ unitBall
        · simp [Set.indicator_of_mem hm]
        · have hz : u.1 x = 0 := image_eq_zero_of_notMem_tsupport fun h => hm (u.2.2.2 h)
          simp [Set.indicator_of_notMem hm, hz]
      rw [hnorm_u]
      have hsum_ij : ∫ x in unitBall, ‖u.1 x‖ ^ 2 =
          ∑ i : Fin 3, ∑ j : Fin 3, ∫ x in unitBall, ((u.1 x).val i j) ^ 2 := by
        have hpt : ∀ x : Vec 3, ‖u.1 x‖ ^ 2 = ∑ i : Fin 3, ∑ j : Fin 3, ((u.1 x).val i j) ^ 2 :=
          fun x => Sym2Tensor.norm_sq_eq (u.1 x)
        simp_rw [hpt]
        have hint_ij : ∀ i j : Fin 3, IntegrableOn (fun x : Vec 3 => ((u.1 x).val i j) ^ 2) unitBall volume :=
          fun i j => (((Sym2Tensor.entryCLM i j).continuous.comp u.2.1.continuous).pow 2).continuousOn.integrableOn_compact
            (closedBallE_isCompact 1) |>.mono_set unitBall_subset_closedBallE
        rw [integral_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ => hint_ij i j]
        refine Finset.sum_congr rfl fun i _ => integral_finsetSum Finset.univ fun j _ => hint_ij i j
      rw [hsum_ij]
      have hentry_le : ∀ i j : Fin 3,
          ∫ x in unitBall, ((u.1 x).val i j) ^ 2 ≤
            3 * (C_slice2 etaSchwartz 2 + 4 * C_slice2 etaSchwartz 1 + C_slice2 etaSchwartz 0) *
              ‖embedL2B ρ‖ ^ 2 := fun i j => by
        have hval : ∀ x : Vec 3, (u.1 x).val i j =
            pderiv b (pderiv a (sliceOp bumpEta i j 1 2 ρ.1)) x +
            2 * pderiv b (pderiv a (sliceOp bumpEta i j 2 1 ρ.1)) x +
            pderiv b (pderiv a (sliceOp bumpEta i j 3 0 ρ.1)) x := fun x => by
          have h1 : (u.1 x).val i j = pderiv b (pderiv a (fun y => ((bogH ρ).1 y).val i j)) x := by
            have hd1 : (fun y => (pderiv a (bogH ρ).1 y).val i j) =
                pderiv a (fun y => ((bogH ρ).1 y).val i j) := by
              funext y
              exact (pderiv_clm_comp (Sym2Tensor.entryCLM i j) (bogH ρ).2.1 a y).symm
            have hd2 : (pderiv b (pderiv a (bogH ρ).1) x).val i j =
                pderiv b (fun y => (pderiv a (bogH ρ).1 y).val i j) x :=
              (pderiv_clm_comp (Sym2Tensor.entryCLM i j) (pderiv_contDiff a (bogH ρ).2.1) b x).symm
            change (pderiv b (pderiv a (bogH ρ).1) x).val i j = _
            rw [hd2, hd1]
          rw [h1]
          have hfun : (fun y => ((bogH ρ).1 y).val i j) = fun y =>
              sliceOp bumpEta i j 1 2 ρ.1 y + 2 * sliceOp bumpEta i j 2 1 ρ.1 y +
              sliceOp bumpEta i j 3 0 ρ.1 y := funext fun y => bogH_entry_eq_sliceOp ρ i j y
          rw [hfun]
          have hc1 := sliceOp_contDiff bumpEta_contDiff ρ.2.1 i j 1 2
          have hc2 := sliceOp_contDiff bumpEta_contDiff ρ.2.1 i j 2 1
          have hc3 := sliceOp_contDiff bumpEta_contDiff ρ.2.1 i j 3 0
          have hpa : pderiv a (fun y => sliceOp bumpEta i j 1 2 ρ.1 y +
              2 * sliceOp bumpEta i j 2 1 ρ.1 y + sliceOp bumpEta i j 3 0 ρ.1 y) =
              fun y => pderiv a (sliceOp bumpEta i j 1 2 ρ.1) y +
                2 * pderiv a (sliceOp bumpEta i j 2 1 ρ.1) y +
                pderiv a (sliceOp bumpEta i j 3 0 ρ.1) y := by
            funext y
            rw [pderiv_add a ((hc1.add (contDiff_const.mul hc2)).differentiable (by simp) y)
                  (hc3.differentiable (by simp) y),
                pderiv_add a (hc1.differentiable (by simp) y)
                  ((contDiff_const.mul hc2).differentiable (by simp) y),
                pderiv_const_mul a 2 (hc2.differentiable (by simp) y)]
          rw [hpa,
              pderiv_add b (((pderiv_contDiff a hc1).add (contDiff_const.mul (pderiv_contDiff a hc2))).differentiable (by simp) x)
                ((pderiv_contDiff a hc3).differentiable (by simp) x),
              pderiv_add b ((pderiv_contDiff a hc1).differentiable (by simp) x)
                ((contDiff_const.mul (pderiv_contDiff a hc2)).differentiable (by simp) x),
              pderiv_const_mul b 2 ((pderiv_contDiff a hc2).differentiable (by simp) x)]
        have hs1 := integral_sq_pderiv2_sliceOp_le bumpEta_contDiff bumpEta_hasCompactSupport
          i j a b (p := 1) (by norm_num) (by norm_num) 2 ρ
        have hs2 := integral_sq_pderiv2_sliceOp_le bumpEta_contDiff bumpEta_hasCompactSupport
          i j a b (p := 2) (by norm_num) (by norm_num) 1 ρ
        have hs3 := integral_sq_pderiv2_sliceOp_le bumpEta_contDiff bumpEta_hasCompactSupport
          i j a b (p := 3) (by norm_num) (by norm_num) 0 ρ
        have hi1 : IntegrableOn (fun x => (pderiv b (pderiv a (sliceOp bumpEta i j 1 2 ρ.1)) x) ^ 2)
            unitBall volume :=
          ((pderiv_contDiff b (pderiv_contDiff a (sliceOp_contDiff bumpEta_contDiff ρ.2.1 i j 1 2))).continuous.pow 2).continuousOn.integrableOn_compact
            (closedBallE_isCompact 1) |>.mono_set unitBall_subset_closedBallE
        have hi2 : IntegrableOn (fun x => (pderiv b (pderiv a (sliceOp bumpEta i j 2 1 ρ.1)) x) ^ 2)
            unitBall volume :=
          ((pderiv_contDiff b (pderiv_contDiff a (sliceOp_contDiff bumpEta_contDiff ρ.2.1 i j 2 1))).continuous.pow 2).continuousOn.integrableOn_compact
            (closedBallE_isCompact 1) |>.mono_set unitBall_subset_closedBallE
        have hi3 : IntegrableOn (fun x => (pderiv b (pderiv a (sliceOp bumpEta i j 3 0 ρ.1)) x) ^ 2)
            unitBall volume :=
          ((pderiv_contDiff b (pderiv_contDiff a (sliceOp_contDiff bumpEta_contDiff ρ.2.1 i j 3 0))).continuous.pow 2).continuousOn.integrableOn_compact
            (closedBallE_isCompact 1) |>.mono_set unitBall_subset_closedBallE
        have hdom_int : IntegrableOn (fun x => 3 * ((pderiv b (pderiv a (sliceOp bumpEta i j 1 2 ρ.1)) x) ^ 2 +
            4 * (pderiv b (pderiv a (sliceOp bumpEta i j 2 1 ρ.1)) x) ^ 2 +
            (pderiv b (pderiv a (sliceOp bumpEta i j 3 0 ρ.1)) x) ^ 2)) unitBall volume :=
          ((hi1.add (hi2.const_mul 4)).add hi3).const_mul 3
        have hu_int : IntegrableOn (fun x => ((u.1 x).val i j) ^ 2) unitBall volume :=
          (((Sym2Tensor.entryCLM i j).continuous.comp u.2.1.continuous).pow 2).continuousOn.integrableOn_compact
            (closedBallE_isCompact 1) |>.mono_set unitBall_subset_closedBallE
        have hmono : ∫ x in unitBall, ((u.1 x).val i j) ^ 2 ≤
            ∫ x in unitBall, 3 * ((pderiv b (pderiv a (sliceOp bumpEta i j 1 2 ρ.1)) x) ^ 2 +
              4 * (pderiv b (pderiv a (sliceOp bumpEta i j 2 1 ρ.1)) x) ^ 2 +
              (pderiv b (pderiv a (sliceOp bumpEta i j 3 0 ρ.1)) x) ^ 2) :=
          setIntegral_mono_on hu_int hdom_int unitBall_measurableSet fun x _ => by
            rw [hval x]
            set t1 := pderiv b (pderiv a (sliceOp bumpEta i j 1 2 ρ.1)) x
            set t2 := pderiv b (pderiv a (sliceOp bumpEta i j 2 1 ρ.1)) x
            set t3 := pderiv b (pderiv a (sliceOp bumpEta i j 3 0 ρ.1)) x
            nlinarith [sq_nonneg (t1 - 2 * t2), sq_nonneg (t1 - t3), sq_nonneg (2 * t2 - t3)]
        have hi12 : IntegrableOn (fun x => (pderiv b (pderiv a (sliceOp bumpEta i j 1 2 ρ.1)) x) ^ 2 +
            4 * (pderiv b (pderiv a (sliceOp bumpEta i j 2 1 ρ.1)) x) ^ 2) unitBall volume :=
          hi1.add (hi2.const_mul 4)
        rw [integral_const_mul, integral_add hi12 hi3,
            integral_add hi1 (hi2.const_mul 4), integral_const_mul] at hmono
        change _ ≤ C_slice2 etaSchwartz 2 * ‖embedL2B ρ‖ ^ 2 at hs1
        change _ ≤ C_slice2 etaSchwartz 1 * ‖embedL2B ρ‖ ^ 2 at hs2
        change _ ≤ C_slice2 etaSchwartz 0 * ‖embedL2B ρ‖ ^ 2 at hs3
        linarith
      calc
        ∑ i : Fin 3, ∑ j : Fin 3, ∫ x in unitBall, ((u.1 x).val i j) ^ 2
            ≤ ∑ _i : Fin 3, ∑ _j : Fin 3,
                (3 * (C_slice2 etaSchwartz 2 + 4 * C_slice2 etaSchwartz 1 + C_slice2 etaSchwartz 0) *
                  ‖embedL2B ρ‖ ^ 2) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry_le i j
        _ = 9 * (3 * (C_slice2 etaSchwartz 2 + 4 * C_slice2 etaSchwartz 1 + C_slice2 etaSchwartz 0)) *
              ‖embedL2B ρ‖ ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num; ring
    calc
      ∑ a : Fin 3, ∑ b : Fin 3, ‖(embedH02 (bogH ρ)).1.d2 a b‖ ^ 2
          ≤ ∑ _a : Fin 3, ∑ _b : Fin 3,
              (9 * (3 * (C_slice2 etaSchwartz 2 + 4 * C_slice2 etaSchwartz 1 + C_slice2 etaSchwartz 0)) *
                ‖embedL2B ρ‖ ^ 2) :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hterm a b
      _ = 81 * (3 * (C_slice2 etaSchwartz 2 + 4 * C_slice2 etaSchwartz 1 + C_slice2 etaSchwartz 0)) *
            ‖embedL2B ρ‖ ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num; ring
  nlinarith [H2Space.homNorm_nonneg (embedH02 (bogH ρ)).1,
    mul_nonneg C_bogH_hom_pos.le (norm_nonneg (embedL2B ρ))]

def C_H_hom : ℝ := (1 + ‖traceRevInv‖) * C_bogH_hom
def C_H : ℝ := 5 * C_H_hom

lemma C_H_hom_pos : 0 < C_H_hom := by
  unfold C_H_hom
  have := C_bogH_hom_pos
  have : 0 ≤ ‖traceRevInv‖ := norm_nonneg traceRevInv
  positivity

lemma C_H_pos : 0 < C_H := by unfold C_H; linarith [C_H_hom_pos]

theorem smoothSolverH_homNorm_le (ρ : CcInfB ℝ) :
    H02.homNorm (embedH02 (smoothSolverH ρ)) ≤ C_H_hom * ‖embedL2B ρ‖ := by
  have htr_hom : H02.homNorm (embedH02 (smoothSolverH ρ)) ≤
      (1 + ‖traceRevInv‖) * H02.homNorm (embedH02 (bogH ρ)) := by
    have hsq : (H02.homNorm (embedH02 (smoothSolverH ρ))) ^ 2 ≤
        ((1 + ‖traceRevInv‖) * H02.homNorm (embedH02 (bogH ρ))) ^ 2 := by
      rw [H02.homNorm, H2Space.homNorm_sq, H02.homNorm, mul_pow, H2Space.homNorm_sq, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      have hd2_eq : ∀ x : Vec 3, (pderivCcInfB b (pderivCcInfB a (smoothSolverH ρ))).1 x =
          traceRevInv ((pderivCcInfB b (pderivCcInfB a (bogH ρ))).1 x) := fun x => by
        change pderiv b (pderiv a (fun y => traceRevInv ((bogH ρ).1 y))) x = _
        have h1 : pderiv a (fun y => traceRevInv ((bogH ρ).1 y)) =
            fun y => traceRevInv (pderiv a (bogH ρ).1 y) :=
          funext fun y => pderiv_clm_comp traceRevInv (bogH ρ).2.1 a y
        rw [h1]
        exact pderiv_clm_comp traceRevInv (pderiv_contDiff a (bogH ρ).2.1) b x
      have hL2_eq : ∀ u : CcInfB Sym2Tensor, ‖embedL2R3 u‖ ^ 2 = ∫ x : Vec 3, ‖u.1 x‖ ^ 2 := fun u => by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        exact integral_congr_ae ((embedL2R3_coeFn u).mono fun x hx => by
          dsimp only; rw [hx, real_inner_self_eq_norm_sq])
      change ‖embedL2R3 (pderivCcInfB b (pderivCcInfB a (smoothSolverH ρ)))‖ ^ 2 ≤
        (1 + ‖traceRevInv‖) ^ 2 * ‖embedL2R3 (pderivCcInfB b (pderivCcInfB a (bogH ρ)))‖ ^ 2
      rw [hL2_eq, hL2_eq, ← integral_const_mul]
      refine integral_mono
        (integrable_norm_sq_vec3 (pderivCcInfB b (pderivCcInfB a (smoothSolverH ρ))).2.1.continuous
          (pderivCcInfB b (pderivCcInfB a (smoothSolverH ρ))).2.2.1)
        ((integrable_norm_sq_vec3 (pderivCcInfB b (pderivCcInfB a (bogH ρ))).2.1.continuous
          (pderivCcInfB b (pderivCcInfB a (bogH ρ))).2.2.1).const_mul _)
        fun x => ?_
      rw [hd2_eq x]
      have hle : ‖traceRevInv ((pderivCcInfB b (pderivCcInfB a (bogH ρ))).1 x)‖ ≤
          (1 + ‖traceRevInv‖) * ‖(pderivCcInfB b (pderivCcInfB a (bogH ρ))).1 x‖ :=
        (traceRevInv.le_opNorm _).trans (by nlinarith [norm_nonneg ((pderivCcInfB b (pderivCcInfB a (bogH ρ))).1 x)])
      have := pow_le_pow_left₀ (norm_nonneg _) hle 2
      simpa [mul_pow] using this
    have hnn1 : 0 ≤ H02.homNorm (embedH02 (smoothSolverH ρ)) := H2Space.homNorm_nonneg _
    have hnn2 : 0 ≤ (1 + ‖traceRevInv‖) * H02.homNorm (embedH02 (bogH ρ)) :=
      mul_nonneg (by linarith [norm_nonneg traceRevInv]) (H2Space.homNorm_nonneg _)
    nlinarith
  calc
    H02.homNorm (embedH02 (smoothSolverH ρ))
        ≤ (1 + ‖traceRevInv‖) * H02.homNorm (embedH02 (bogH ρ)) := htr_hom
    _ ≤ (1 + ‖traceRevInv‖) * (C_bogH_hom * ‖embedL2B ρ‖) := by
        gcongr; exact bogH_homNorm_le ρ
    _ = C_H_hom * ‖embedL2B ρ‖ := by unfold C_H_hom; ring

theorem smoothSolverH_norm_le (ρ : CcInfB ℝ) :
    ‖embedH02 (smoothSolverH ρ)‖ ≤ C_H * ‖embedL2B ρ‖ := by
  calc
    ‖embedH02 (smoothSolverH ρ)‖ ≤ 5 * H02.homNorm (embedH02 (smoothSolverH ρ)) :=
      H02.norm_le_five_homNorm _
    _ ≤ 5 * (C_H_hom * ‖embedL2B ρ‖) := by gcongr; exact smoothSolverH_homNorm_le ρ
    _ = C_H * ‖embedL2B ρ‖ := by unfold C_H; ring

def coordCcInfB (j : Fin 3) (J : CcInfB EuclVec) : CcInfB ℝ :=
  ⟨fun x => ofE3 (J.1 x) j,
   (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) j).comp (ofE3.contDiff.comp J.2.1),
   J.2.2.1.comp_left (g := fun v : EuclVec => ofE3 v j) (by simp),
   (closure_minimal (fun x hx => subset_closure fun h0 =>
     (Function.mem_support.mp hx) (by simp [h0])) isClosed_closure).trans J.2.2.2⟩

lemma norm_embedL2B_coordCcInfB_le (j : Fin 3) (J : CcInfB EuclVec) :
    ‖embedL2B (coordCcInfB j J)‖ ^ 2 ≤ ‖embedL2B J‖ ^ 2 := by
  have h1 : ‖embedL2B (coordCcInfB j J)‖ ^ 2 = ∫ x in unitBall, (ofE3 (J.1 x) j) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact setIntegral_congr_ae unitBall_measurableSet
      ((ae_restrict_iff' unitBall_measurableSet).mp (embedL2B_coeFn (coordCcInfB j J)) |>.mono fun x hx hm => by
        rw [hx hm]; simp [coordCcInfB, sq])
  have h2 : ‖embedL2B J‖ ^ 2 = ∫ x in unitBall, ‖J.1 x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact setIntegral_congr_ae unitBall_measurableSet
      ((ae_restrict_iff' unitBall_measurableSet).mp (embedL2B_coeFn J) |>.mono fun x hx hm => by
        rw [hx hm, real_inner_self_eq_norm_sq])
  rw [h1, h2]
  refine setIntegral_mono_on
    ((((coordCcInfB j J).2.1.continuous.pow 2).continuousOn.integrableOn_compact (closedBallE_isCompact 1)).mono_set
      unitBall_subset_closedBallE)
    (((J.2.1.continuous.norm.pow 2).continuousOn.integrableOn_compact (closedBallE_isCompact 1)).mono_set
      unitBall_subset_closedBallE)
    unitBall_measurableSet fun x _ => ?_
  have ha : |(J.1 x) j| ≤ ‖J.1 x‖ := norm_apply_le_norm_euclVec (J.1 x) j
  have hsq : ((J.1 x) j) ^ 2 ≤ ‖J.1 x‖ ^ 2 := by
    rw [← sq_abs ((J.1 x) j)]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  simpa [ofE3] using hsq

lemma bogMW_entry_eq_sliceOp (J : CcInfB EuclVec) (i k : Fin 3) (x : Vec 3) :
    (bogMWVal (fun y => ofE3 (J.1 y)) x).val i k =
      ∑ j : Fin 3,
        (sliceOp (pderiv j bumpEta) i k 0 3 (coordCcInfB j J).1 x +
         3 * sliceOp (pderiv j bumpEta) i k 1 2 (coordCcInfB j J).1 x +
         3 * sliceOp (pderiv j bumpEta) i k 2 1 (coordCcInfB j J).1 x +
         sliceOp (pderiv j bumpEta) i k 3 0 (coordCcInfB j J).1 x) := by
  change ∫ q in bogBox, bogMWIntegrand (fun y => ofE3 (J.1 y)) i k x q = _
  unfold sliceOp
  have hint : ∀ (j : Fin 3) (p m : ℕ), IntegrableOn (fun q : Vec 4 =>
      (q 0) ^ p * Real.sin (q 1) * sphDir (q 1) (q 2) i * sphDir (q 1) (q 2) k * (q 3) ^ m *
        pderiv j bumpEta (x + q 3 • sphDir (q 1) (q 2)) *
        (coordCcInfB j J).1 (x - q 0 • sphDir (q 1) (q 2))) bogBox volume :=
    fun j p m => integrableOn_bogBox_of_continuous
      ((sliceOp_integrand_contDiff (pderiv_contDiff j bumpEta_contDiff) (coordCcInfB j J).2.1 i k p m).continuous.comp
        (continuous_const.prodMk continuous_id))
  have hsum_j : ∀ j : Fin 3,
      (∫ q in bogBox, (q 0) ^ 0 * Real.sin (q 1) * sphDir (q 1) (q 2) i * sphDir (q 1) (q 2) k *
          (q 3) ^ 3 * pderiv j bumpEta (x + q 3 • sphDir (q 1) (q 2)) *
          (coordCcInfB j J).1 (x - q 0 • sphDir (q 1) (q 2))) +
      3 * (∫ q in bogBox, (q 0) ^ 1 * Real.sin (q 1) * sphDir (q 1) (q 2) i * sphDir (q 1) (q 2) k *
          (q 3) ^ 2 * pderiv j bumpEta (x + q 3 • sphDir (q 1) (q 2)) *
          (coordCcInfB j J).1 (x - q 0 • sphDir (q 1) (q 2))) +
      3 * (∫ q in bogBox, (q 0) ^ 2 * Real.sin (q 1) * sphDir (q 1) (q 2) i * sphDir (q 1) (q 2) k *
          (q 3) ^ 1 * pderiv j bumpEta (x + q 3 • sphDir (q 1) (q 2)) *
          (coordCcInfB j J).1 (x - q 0 • sphDir (q 1) (q 2))) +
      (∫ q in bogBox, (q 0) ^ 3 * Real.sin (q 1) * sphDir (q 1) (q 2) i * sphDir (q 1) (q 2) k *
          (q 3) ^ 0 * pderiv j bumpEta (x + q 3 • sphDir (q 1) (q 2)) *
          (coordCcInfB j J).1 (x - q 0 • sphDir (q 1) (q 2))) =
      ∫ q in bogBox, Real.sin (q 1) * sphDir (q 1) (q 2) i * sphDir (q 1) (q 2) k *
        (q 3 + q 0) ^ 3 * (pderiv j bumpEta (x + q 3 • sphDir (q 1) (q 2)) *
          ofE3 (J.1 (x - q 0 • sphDir (q 1) (q 2))) j) := fun j => by
    have h01 : IntegrableOn (fun q : Vec 4 =>
        (q 0) ^ 0 * Real.sin (q 1) * sphDir (q 1) (q 2) i * sphDir (q 1) (q 2) k *
          (q 3) ^ 3 * pderiv j bumpEta (x + q 3 • sphDir (q 1) (q 2)) *
          (coordCcInfB j J).1 (x - q 0 • sphDir (q 1) (q 2)) +
        3 * ((q 0) ^ 1 * Real.sin (q 1) * sphDir (q 1) (q 2) i * sphDir (q 1) (q 2) k *
          (q 3) ^ 2 * pderiv j bumpEta (x + q 3 • sphDir (q 1) (q 2)) *
          (coordCcInfB j J).1 (x - q 0 • sphDir (q 1) (q 2)))) bogBox volume :=
      (hint j 0 3).add ((hint j 1 2).const_mul 3)
    have h012 : IntegrableOn (fun q : Vec 4 =>
        ((q 0) ^ 0 * Real.sin (q 1) * sphDir (q 1) (q 2) i * sphDir (q 1) (q 2) k *
          (q 3) ^ 3 * pderiv j bumpEta (x + q 3 • sphDir (q 1) (q 2)) *
          (coordCcInfB j J).1 (x - q 0 • sphDir (q 1) (q 2)) +
        3 * ((q 0) ^ 1 * Real.sin (q 1) * sphDir (q 1) (q 2) i * sphDir (q 1) (q 2) k *
          (q 3) ^ 2 * pderiv j bumpEta (x + q 3 • sphDir (q 1) (q 2)) *
          (coordCcInfB j J).1 (x - q 0 • sphDir (q 1) (q 2)))) +
        3 * ((q 0) ^ 2 * Real.sin (q 1) * sphDir (q 1) (q 2) i * sphDir (q 1) (q 2) k *
          (q 3) ^ 1 * pderiv j bumpEta (x + q 3 • sphDir (q 1) (q 2)) *
          (coordCcInfB j J).1 (x - q 0 • sphDir (q 1) (q 2)))) bogBox volume :=
      h01.add ((hint j 2 1).const_mul 3)
    rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hint j 0 3) ((hint j 1 2).const_mul 3),
        ← integral_add h01 ((hint j 2 1).const_mul 3),
        ← integral_add h012 (hint j 3 0)]
    refine setIntegral_congr_fun bogBox_measurableSet fun q _ => ?_
    dsimp only [coordCcInfB]; ring
  simp_rw [hsum_j]
  have hint_j : ∀ j : Fin 3, IntegrableOn (fun q : Vec 4 =>
      Real.sin (q 1) * sphDir (q 1) (q 2) i * sphDir (q 1) (q 2) k *
        (q 3 + q 0) ^ 3 * (pderiv j bumpEta (x + q 3 • sphDir (q 1) (q 2)) *
          ofE3 (J.1 (x - q 0 • sphDir (q 1) (q 2))) j)) bogBox volume := fun j => by
    have hcont : Continuous (fun q : Vec 4 =>
        Real.sin (q 1) * sphDir (q 1) (q 2) i * sphDir (q 1) (q 2) k *
          (q 3 + q 0) ^ 3 * (pderiv j bumpEta (x + q 3 • sphDir (q 1) (q 2)) *
            ofE3 (J.1 (x - q 0 • sphDir (q 1) (q 2))) j)) := by
      have hr : Continuous (fun q : Vec 4 => q 0) := continuous_apply 0
      have hθ : Continuous (fun q : Vec 4 => q 1) := continuous_apply 1
      have hφ : Continuous (fun q : Vec 4 => q 2) := continuous_apply 2
      have ht : Continuous (fun q : Vec 4 => q 3) := continuous_apply 3
      have hω : Continuous (fun q : Vec 4 => sphDir (q 1) (q 2)) :=
        sphDir_contDiff.continuous.comp (hθ.prodMk hφ)
      exact ((((Real.continuous_sin.comp hθ).mul ((continuous_apply i).comp hω)).mul
        ((continuous_apply k).comp hω)).mul ((ht.add hr).pow 3)).mul
        (((pderiv_contDiff j bumpEta_contDiff).continuous.comp (continuous_const.add (ht.smul hω))).mul
          ((coordCcInfB j J).2.1.continuous.comp (continuous_const.sub (hr.smul hω))))
    exact integrableOn_bogBox_of_continuous hcont
  rw [← integral_finsetSum Finset.univ fun j _ => hint_j j]
  refine setIntegral_congr_fun bogBox_measurableSet fun q _ => ?_
  dsimp only [bogMWIntegrand]
  rw [Finset.mul_sum]

def C_bogMW_entry : ℝ :=
  3 * ∑ j : Fin 3, (4 * (C_slice1 (dEtaSchwartz j) 3 + 9 * C_slice1 (dEtaSchwartz j) 2 +
    9 * C_slice1 (dEtaSchwartz j) 1 + C_slice1 (dEtaSchwartz j) 0))

lemma C_bogMW_entry_pos : 0 < C_bogMW_entry := by
  unfold C_bogMW_entry
  have hsum : 0 < ∑ j : Fin 3, (4 * (C_slice1 (dEtaSchwartz j) 3 + 9 * C_slice1 (dEtaSchwartz j) 2 +
      9 * C_slice1 (dEtaSchwartz j) 1 + C_slice1 (dEtaSchwartz j) 0)) := by
    refine Finset.sum_pos (fun j _ => ?_) Finset.univ_nonempty
    have := C_slice1_pos (dEtaSchwartz j) 3
    have := C_slice1_pos (dEtaSchwartz j) 2
    have := C_slice1_pos (dEtaSchwartz j) 1
    have := C_slice1_pos (dEtaSchwartz j) 0
    positivity
  linarith

def C_bogM_fr : ℝ :=
  (volume unitBall).toReal * (∑ a : Fin 3, ∫ x in unitBall, (pderiv a bumpEta x) ^ 2) + 1

lemma C_bogM_fr_pos : 0 < C_bogM_fr := by
  unfold C_bogM_fr
  have h1 : 0 ≤ (volume unitBall).toReal := ENNReal.toReal_nonneg
  have h2 : 0 ≤ ∑ a : Fin 3, ∫ x in unitBall, (pderiv a bumpEta x) ^ 2 :=
    Finset.sum_nonneg fun _ _ => setIntegral_nonneg unitBall_measurableSet fun _ _ => sq_nonneg _
  have : 0 ≤ (volume unitBall).toReal * (∑ a : Fin 3, ∫ x in unitBall, (pderiv a bumpEta x) ^ 2) :=
    mul_nonneg h1 h2
  linarith

def C_bogM_hom : ℝ :=
  Real.sqrt (27 * (2 * (C_bogMW_entry + C_bogM_fr)))

lemma C_bogM_hom_pos : 0 < C_bogM_hom := by
  unfold C_bogM_hom
  have := C_bogMW_entry_pos; have := C_bogM_fr_pos
  exact Real.sqrt_pos.mpr (by positivity)

lemma sq_integral_norm_unitBall_le (J : CcInfB EuclVec) :
    (∫ y in unitBall, ‖J.1 y‖) ^ 2 ≤ (volume unitBall).toReal * ‖embedL2B J‖ ^ 2 := by
  have hB_fin : volume unitBall < ⊤ :=
    lt_of_le_of_lt (measure_mono unitBall_subset_closedBallE) (closedBallE_isCompact 1).measure_lt_top
  have hB_pos : 0 < (volume unitBall).toReal := by
    have htr : volume unitBall = volume (Metric.ball (0 : EuclVec) 1) := by
      rw [← toE3_preimage_ball_one]
      exact toE3_measurePreserving.measure_preimage measurableSet_ball.nullMeasurableSet
    rw [htr]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  set V : ℝ := (volume unitBall).toReal
  set A : ℝ := ∫ y in unitBall, ‖J.1 y‖
  set B : ℝ := ∫ y in unitBall, ‖J.1 y‖ ^ 2
  have hB_eq : B = ‖embedL2B J‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact (setIntegral_congr_ae unitBall_measurableSet
      ((ae_restrict_iff' unitBall_measurableSet).mp (embedL2B_coeFn J) |>.mono fun x hx hm => by
        rw [hx hm, real_inner_self_eq_norm_sq])).symm
  set t : ℝ := A / V
  have hJ1_int : IntegrableOn (fun y : Vec 3 => ‖J.1 y‖) unitBall volume :=
    (J.2.1.continuous.norm.continuousOn.integrableOn_compact (closedBallE_isCompact 1)).mono_set unitBall_subset_closedBallE
  have hJ2_int : IntegrableOn (fun y : Vec 3 => ‖J.1 y‖ ^ 2) unitBall volume :=
    ((J.2.1.continuous.norm.pow 2).continuousOn.integrableOn_compact (closedBallE_isCompact 1)).mono_set unitBall_subset_closedBallE
  have hnonneg : 0 ≤ ∫ y in unitBall, (t ^ 2 - 2 * t * ‖J.1 y‖ + ‖J.1 y‖ ^ 2) :=
    setIntegral_nonneg unitBall_measurableSet fun y _ => by
      have : t ^ 2 - 2 * t * ‖J.1 y‖ + ‖J.1 y‖ ^ 2 = (t - ‖J.1 y‖) ^ 2 := by ring
      rw [this]; exact sq_nonneg _
  have hc_int : IntegrableOn (fun _ : Vec 3 => t ^ 2) unitBall volume :=
    integrableOn_const (hs := hB_fin.ne)
  have hsub_int : IntegrableOn (fun y : Vec 3 => t ^ 2 - 2 * t * ‖J.1 y‖) unitBall volume :=
    hc_int.sub (hJ1_int.const_mul (2 * t))
  rw [integral_add hsub_int hJ2_int,
      integral_sub hc_int (hJ1_int.const_mul (2 * t)),
      setIntegral_const, Measure.real_def, smul_eq_mul, integral_const_mul] at hnonneg
  change 0 ≤ V * t ^ 2 - 2 * t * A + B at hnonneg
  have hcalc : V * t ^ 2 - 2 * t * A + B = B - A ^ 2 / V := by
    dsimp only [t]; field_simp [hB_pos.ne']; ring
  rw [hcalc] at hnonneg
  have hdiv : A ^ 2 / V ≤ B := by linarith
  have hAB : A ^ 2 ≤ V * B := by
    have := (div_le_iff₀ hB_pos).mp hdiv; linarith
  simpa [hB_eq] using hAB

lemma bogM_homNorm_le (J : CcInfB EuclVec) :
    H01.homNorm (embedH01 (bogM J)) ≤ C_bogM_hom * ‖embedL2B J‖ := by
  have hsq : (H01.homNorm (embedH01 (bogM J))) ^ 2 ≤ (C_bogM_hom * ‖embedL2B J‖) ^ 2 := by
    rw [H01.homNorm, H1Space.homNorm_sq, mul_pow]
    have hCsq : C_bogM_hom ^ 2 = 27 * (2 * (C_bogMW_entry + C_bogM_fr)) := by
      unfold C_bogM_hom
      have := C_bogMW_entry_pos; have := C_bogM_fr_pos
      exact Real.sq_sqrt (by positivity)
    rw [hCsq]
    have hterm : ∀ a : Fin 3,
        ‖(embedH01 (bogM J)).1.d1 a‖ ^ 2 ≤
          9 * (2 * (C_bogMW_entry + C_bogM_fr)) * ‖embedL2B J‖ ^ 2 := fun a => by
      let u := pderivCcInfB a (bogM J)
      have hnorm_u : ‖(embedH01 (bogM J)).1.d1 a‖ ^ 2 = ∫ x in unitBall, ‖u.1 x‖ ^ 2 := by
        change ‖embedL2R3 u‖ ^ 2 = _
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have h1 : ∫ x : Vec 3, ⟪(embedL2R3 u : Vec 3 → Sym2Tensor) x, (embedL2R3 u : Vec 3 → Sym2Tensor) x⟫ =
            ∫ x : Vec 3, ‖u.1 x‖ ^ 2 :=
          integral_congr_ae ((embedL2R3_coeFn u).mono fun x hx => by
            dsimp only; rw [hx, real_inner_self_eq_norm_sq])
        rw [h1, ← integral_indicator unitBall_measurableSet]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        by_cases hm : x ∈ unitBall
        · simp [Set.indicator_of_mem hm]
        · have hz : u.1 x = 0 := image_eq_zero_of_notMem_tsupport fun h => hm (u.2.2.2 h)
          simp [Set.indicator_of_notMem hm, hz]
      rw [hnorm_u]
      have hsum_ik : ∫ x in unitBall, ‖u.1 x‖ ^ 2 =
          ∑ i : Fin 3, ∑ k : Fin 3, ∫ x in unitBall, ((u.1 x).val i k) ^ 2 := by
        have hpt : ∀ x : Vec 3, ‖u.1 x‖ ^ 2 = ∑ i : Fin 3, ∑ k : Fin 3, ((u.1 x).val i k) ^ 2 :=
          fun x => Sym2Tensor.norm_sq_eq (u.1 x)
        simp_rw [hpt]
        have hint_ik : ∀ i k : Fin 3, IntegrableOn (fun x : Vec 3 => ((u.1 x).val i k) ^ 2) unitBall volume :=
          fun i k => (((Sym2Tensor.entryCLM i k).continuous.comp u.2.1.continuous).pow 2).continuousOn.integrableOn_compact
            (closedBallE_isCompact 1) |>.mono_set unitBall_subset_closedBallE
        rw [integral_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun k _ => hint_ik i k]
        refine Finset.sum_congr rfl fun i _ => integral_finsetSum Finset.univ fun k _ => hint_ik i k
      rw [hsum_ik]
      have hentry_le : ∀ i k : Fin 3,
          ∫ x in unitBall, ((u.1 x).val i k) ^ 2 ≤
            2 * (C_bogMW_entry + C_bogM_fr) * ‖embedL2B J‖ ^ 2 := fun i k => by
        set c_fr : ℝ := (1 / 2 : ℝ) * ∫ y : Vec 3, (y i * ofE3 (J.1 y) k + y k * ofE3 (J.1 y) i)
        have hval : ∀ x : Vec 3, (u.1 x).val i k =
            -(pderiv a (fun y => (bogMWVal (fun z => ofE3 (J.1 z)) y).val i k) x) +
              c_fr * pderiv a bumpEta x := fun x => by
          have h1 : (u.1 x).val i k = pderiv a (fun y => ((bogM J).1 y).val i k) x :=
            (pderiv_clm_comp (Sym2Tensor.entryCLM i k) (bogM J).2.1 a x).symm
          rw [h1]
          have hfun : (fun y => ((bogM J).1 y).val i k) =
              fun y => -(bogMWVal (fun z => ofE3 (J.1 z)) y).val i k + c_fr * bumpEta y :=
            funext fun y => by change -(bogMWVal (fun z => ofE3 (J.1 z)) y).val i k + _ = _; rfl
          rw [hfun]
          have hmw_cd : ContDiff ℝ ∞ (fun y => (bogMWVal (fun z => ofE3 (J.1 z)) y).val i k) :=
            (Sym2Tensor.entryCLM i k).contDiff.comp (bogMWVal_contDiff (ofE3.contDiff.comp J.2.1))
          rw [pderiv_add a (hmw_cd.neg.differentiable (by simp) x)
                ((contDiff_const.mul bumpEta_contDiff).differentiable (by simp) x),
              pderiv_neg a, pderiv_const_mul a c_fr (bumpEta_contDiff.differentiable (by simp) x)]

        have hmw_le : ∫ x in unitBall, (pderiv a (fun y => (bogMWVal (fun z => ofE3 (J.1 z)) y).val i k) x) ^ 2 ≤
            C_bogMW_entry * ‖embedL2B J‖ ^ 2 := by
          have hfun_mw : (fun y => (bogMWVal (fun z => ofE3 (J.1 z)) y).val i k) = fun y =>
              ∑ j : Fin 3,
                (sliceOp (pderiv j bumpEta) i k 0 3 (coordCcInfB j J).1 y +
                 3 * sliceOp (pderiv j bumpEta) i k 1 2 (coordCcInfB j J).1 y +
                 3 * sliceOp (pderiv j bumpEta) i k 2 1 (coordCcInfB j J).1 y +
                 sliceOp (pderiv j bumpEta) i k 3 0 (coordCcInfB j J).1 y) :=
            funext fun y => bogMW_entry_eq_sliceOp J i k y
          have hpd_mw : ∀ x : Vec 3,
              pderiv a (fun y => (bogMWVal (fun z => ofE3 (J.1 z)) y).val i k) x =
              ∑ j : Fin 3,
                (pderiv a (sliceOp (pderiv j bumpEta) i k 0 3 (coordCcInfB j J).1) x +
                 3 * pderiv a (sliceOp (pderiv j bumpEta) i k 1 2 (coordCcInfB j J).1) x +
                 3 * pderiv a (sliceOp (pderiv j bumpEta) i k 2 1 (coordCcInfB j J).1) x +
                 pderiv a (sliceOp (pderiv j bumpEta) i k 3 0 (coordCcInfB j J).1) x) := fun x => by
            rw [hfun_mw]
            have hcd_j : ∀ j : Fin 3, ContDiff ℝ ∞ (fun y =>
                sliceOp (pderiv j bumpEta) i k 0 3 (coordCcInfB j J).1 y +
                3 * sliceOp (pderiv j bumpEta) i k 1 2 (coordCcInfB j J).1 y +
                3 * sliceOp (pderiv j bumpEta) i k 2 1 (coordCcInfB j J).1 y +
                sliceOp (pderiv j bumpEta) i k 3 0 (coordCcInfB j J).1 y) := fun j =>
              (((sliceOp_contDiff (pderiv_contDiff j bumpEta_contDiff) (coordCcInfB j J).2.1 i k 0 3).add
                (contDiff_const.mul (sliceOp_contDiff (pderiv_contDiff j bumpEta_contDiff) (coordCcInfB j J).2.1 i k 1 2))).add
                (contDiff_const.mul (sliceOp_contDiff (pderiv_contDiff j bumpEta_contDiff) (coordCcInfB j J).2.1 i k 2 1))).add
                (sliceOp_contDiff (pderiv_contDiff j bumpEta_contDiff) (coordCcInfB j J).2.1 i k 3 0)
            rw [pderiv_sum Finset.univ a (fun j _ => (hcd_j j).differentiable (by simp) x)]
            refine Finset.sum_congr rfl fun j _ => ?_
            have c0 := sliceOp_contDiff (pderiv_contDiff j bumpEta_contDiff) (coordCcInfB j J).2.1 i k 0 3
            have c1 := sliceOp_contDiff (pderiv_contDiff j bumpEta_contDiff) (coordCcInfB j J).2.1 i k 1 2
            have c2 := sliceOp_contDiff (pderiv_contDiff j bumpEta_contDiff) (coordCcInfB j J).2.1 i k 2 1
            have c3 := sliceOp_contDiff (pderiv_contDiff j bumpEta_contDiff) (coordCcInfB j J).2.1 i k 3 0
            rw [pderiv_add a (((c0.add (contDiff_const.mul c1)).add (contDiff_const.mul c2)).differentiable (by simp) x)
                  (c3.differentiable (by simp) x),
                pderiv_add a ((c0.add (contDiff_const.mul c1)).differentiable (by simp) x)
                  ((contDiff_const.mul c2).differentiable (by simp) x),
                pderiv_add a (c0.differentiable (by simp) x)
                  ((contDiff_const.mul c1).differentiable (by simp) x),
                pderiv_const_mul a 3 (c1.differentiable (by simp) x),
                pderiv_const_mul a 3 (c2.differentiable (by simp) x)]

          have hj_le : ∀ j : Fin 3,
              ∫ x in unitBall,
                (pderiv a (sliceOp (pderiv j bumpEta) i k 0 3 (coordCcInfB j J).1) x +
                 3 * pderiv a (sliceOp (pderiv j bumpEta) i k 1 2 (coordCcInfB j J).1) x +
                 3 * pderiv a (sliceOp (pderiv j bumpEta) i k 2 1 (coordCcInfB j J).1) x +
                 pderiv a (sliceOp (pderiv j bumpEta) i k 3 0 (coordCcInfB j J).1) x) ^ 2 ≤
                4 * (C_slice1 (dEtaSchwartz j) 3 + 9 * C_slice1 (dEtaSchwartz j) 2 +
                  9 * C_slice1 (dEtaSchwartz j) 1 + C_slice1 (dEtaSchwartz j) 0) *
                  ‖embedL2B J‖ ^ 2 := fun j => by
            have hs0 := integral_sq_pderiv_sliceOp_le (pderiv_contDiff j bumpEta_contDiff)
              (hasCompactSupport_pderiv j bumpEta_hasCompactSupport) i k a (p := 0) (by norm_num) 3 (coordCcInfB j J)
            have hs1 := integral_sq_pderiv_sliceOp_le (pderiv_contDiff j bumpEta_contDiff)
              (hasCompactSupport_pderiv j bumpEta_hasCompactSupport) i k a (p := 1) (by norm_num) 2 (coordCcInfB j J)
            have hs2 := integral_sq_pderiv_sliceOp_le (pderiv_contDiff j bumpEta_contDiff)
              (hasCompactSupport_pderiv j bumpEta_hasCompactSupport) i k a (p := 2) (by norm_num) 1 (coordCcInfB j J)
            have hs3 := integral_sq_pderiv_sliceOp_le (pderiv_contDiff j bumpEta_contDiff)
              (hasCompactSupport_pderiv j bumpEta_hasCompactSupport) i k a (p := 3) (by norm_num) 0 (coordCcInfB j J)
            have hi : ∀ p m : ℕ, IntegrableOn (fun x =>
                (pderiv a (sliceOp (pderiv j bumpEta) i k p m (coordCcInfB j J).1) x) ^ 2) unitBall volume :=
              fun p m => ((pderiv_contDiff a (sliceOp_contDiff (pderiv_contDiff j bumpEta_contDiff)
                (coordCcInfB j J).2.1 i k p m)).continuous.pow 2).continuousOn.integrableOn_compact
                (closedBallE_isCompact 1) |>.mono_set unitBall_subset_closedBallE
            have hi01 : IntegrableOn (fun x =>
                (pderiv a (sliceOp (pderiv j bumpEta) i k 0 3 (coordCcInfB j J).1) x) ^ 2 +
                  9 * (pderiv a (sliceOp (pderiv j bumpEta) i k 1 2 (coordCcInfB j J).1) x) ^ 2) unitBall volume :=
              (hi 0 3).add ((hi 1 2).const_mul 9)
            have hi012 : IntegrableOn (fun x =>
                ((pderiv a (sliceOp (pderiv j bumpEta) i k 0 3 (coordCcInfB j J).1) x) ^ 2 +
                  9 * (pderiv a (sliceOp (pderiv j bumpEta) i k 1 2 (coordCcInfB j J).1) x) ^ 2) +
                  9 * (pderiv a (sliceOp (pderiv j bumpEta) i k 2 1 (coordCcInfB j J).1) x) ^ 2) unitBall volume :=
              hi01.add ((hi 2 1).const_mul 9)
            have hdom_j : IntegrableOn (fun x =>
                4 * ((pderiv a (sliceOp (pderiv j bumpEta) i k 0 3 (coordCcInfB j J).1) x) ^ 2 +
                  9 * (pderiv a (sliceOp (pderiv j bumpEta) i k 1 2 (coordCcInfB j J).1) x) ^ 2 +
                  9 * (pderiv a (sliceOp (pderiv j bumpEta) i k 2 1 (coordCcInfB j J).1) x) ^ 2 +
                  (pderiv a (sliceOp (pderiv j bumpEta) i k 3 0 (coordCcInfB j J).1) x) ^ 2)) unitBall volume :=
              (hi012.add (hi 3 0)).const_mul 4
            have hlhs_j : IntegrableOn (fun x =>
                (pderiv a (sliceOp (pderiv j bumpEta) i k 0 3 (coordCcInfB j J).1) x +
                 3 * pderiv a (sliceOp (pderiv j bumpEta) i k 1 2 (coordCcInfB j J).1) x +
                 3 * pderiv a (sliceOp (pderiv j bumpEta) i k 2 1 (coordCcInfB j J).1) x +
                 pderiv a (sliceOp (pderiv j bumpEta) i k 3 0 (coordCcInfB j J).1) x) ^ 2) unitBall volume :=
              ((((((pderiv_contDiff a (sliceOp_contDiff (pderiv_contDiff j bumpEta_contDiff) (coordCcInfB j J).2.1 i k 0 3)).continuous).add
                (continuous_const.mul (pderiv_contDiff a (sliceOp_contDiff (pderiv_contDiff j bumpEta_contDiff) (coordCcInfB j J).2.1 i k 1 2)).continuous)).add
                (continuous_const.mul (pderiv_contDiff a (sliceOp_contDiff (pderiv_contDiff j bumpEta_contDiff) (coordCcInfB j J).2.1 i k 2 1)).continuous)).add
                (pderiv_contDiff a (sliceOp_contDiff (pderiv_contDiff j bumpEta_contDiff) (coordCcInfB j J).2.1 i k 3 0)).continuous).pow 2).continuousOn.integrableOn_compact
                (closedBallE_isCompact 1) |>.mono_set unitBall_subset_closedBallE
            have hmono := setIntegral_mono_on hlhs_j hdom_j unitBall_measurableSet fun x _ => by
              set r1 := pderiv a (sliceOp (pderiv j bumpEta) i k 0 3 (coordCcInfB j J).1) x
              set r2 := 3 * pderiv a (sliceOp (pderiv j bumpEta) i k 1 2 (coordCcInfB j J).1) x
              set r3 := 3 * pderiv a (sliceOp (pderiv j bumpEta) i k 2 1 (coordCcInfB j J).1) x
              set r4 := pderiv a (sliceOp (pderiv j bumpEta) i k 3 0 (coordCcInfB j J).1) x
              have hcs4 : (r1 + r2 + r3 + r4) ^ 2 ≤ 4 * (r1 ^ 2 + r2 ^ 2 + r3 ^ 2 + r4 ^ 2) := by
                nlinarith [sq_nonneg (r1 - r2), sq_nonneg (r1 - r3), sq_nonneg (r1 - r4),
                  sq_nonneg (r2 - r3), sq_nonneg (r2 - r4), sq_nonneg (r3 - r4)]
              have hr : r1 ^ 2 + r2 ^ 2 + r3 ^ 2 + r4 ^ 2 =
                  (pderiv a (sliceOp (pderiv j bumpEta) i k 0 3 (coordCcInfB j J).1) x) ^ 2 +
                  9 * (pderiv a (sliceOp (pderiv j bumpEta) i k 1 2 (coordCcInfB j J).1) x) ^ 2 +
                  9 * (pderiv a (sliceOp (pderiv j bumpEta) i k 2 1 (coordCcInfB j J).1) x) ^ 2 +
                  (pderiv a (sliceOp (pderiv j bumpEta) i k 3 0 (coordCcInfB j J).1) x) ^ 2 := by
                dsimp only [r1, r2, r3, r4]; ring
              linarith
            rw [integral_const_mul,
                integral_add hi012 (hi 3 0),
                integral_add hi01 ((hi 2 1).const_mul 9),
                integral_add (hi 0 3) ((hi 1 2).const_mul 9),
                integral_const_mul, integral_const_mul] at hmono
            have hcoord := norm_embedL2B_coordCcInfB_le j J
            have hCpos : 0 ≤ 4 * (C_slice1 (dEtaSchwartz j) 3 + 9 * C_slice1 (dEtaSchwartz j) 2 +
                9 * C_slice1 (dEtaSchwartz j) 1 + C_slice1 (dEtaSchwartz j) 0) := by
              have := C_slice1_pos (dEtaSchwartz j) 3; have := C_slice1_pos (dEtaSchwartz j) 2
              have := C_slice1_pos (dEtaSchwartz j) 1; have := C_slice1_pos (dEtaSchwartz j) 0
              positivity
            have hstep : ∫ x in unitBall,
                (pderiv a (sliceOp (pderiv j bumpEta) i k 0 3 (coordCcInfB j J).1) x +
                 3 * pderiv a (sliceOp (pderiv j bumpEta) i k 1 2 (coordCcInfB j J).1) x +
                 3 * pderiv a (sliceOp (pderiv j bumpEta) i k 2 1 (coordCcInfB j J).1) x +
                 pderiv a (sliceOp (pderiv j bumpEta) i k 3 0 (coordCcInfB j J).1) x) ^ 2 ≤
                4 * (C_slice1 (dEtaSchwartz j) 3 + 9 * C_slice1 (dEtaSchwartz j) 2 +
                  9 * C_slice1 (dEtaSchwartz j) 1 + C_slice1 (dEtaSchwartz j) 0) *
                  ‖embedL2B (coordCcInfB j J)‖ ^ 2 := by
              change _ ≤ C_slice1 (dEtaSchwartz j) 3 * ‖embedL2B (coordCcInfB j J)‖ ^ 2 at hs0
              change _ ≤ C_slice1 (dEtaSchwartz j) 2 * ‖embedL2B (coordCcInfB j J)‖ ^ 2 at hs1
              change _ ≤ C_slice1 (dEtaSchwartz j) 1 * ‖embedL2B (coordCcInfB j J)‖ ^ 2 at hs2
              change _ ≤ C_slice1 (dEtaSchwartz j) 0 * ‖embedL2B (coordCcInfB j J)‖ ^ 2 at hs3
              linarith
            exact hstep.trans (mul_le_mul_of_nonneg_left hcoord hCpos)
          have hint_mw : IntegrableOn (fun x =>
              (pderiv a (fun y => (bogMWVal (fun z => ofE3 (J.1 z)) y).val i k) x) ^ 2) unitBall volume :=
            (((pderiv_contDiff a ((Sym2Tensor.entryCLM i k).contDiff.comp
              (bogMWVal_contDiff (ofE3.contDiff.comp J.2.1)))).continuous.pow 2).continuousOn.integrableOn_compact
              (closedBallE_isCompact 1)).mono_set unitBall_subset_closedBallE
          have hint_j_sq : ∀ j : Fin 3, IntegrableOn (fun x =>
              (pderiv a (sliceOp (pderiv j bumpEta) i k 0 3 (coordCcInfB j J).1) x +
               3 * pderiv a (sliceOp (pderiv j bumpEta) i k 1 2 (coordCcInfB j J).1) x +
               3 * pderiv a (sliceOp (pderiv j bumpEta) i k 2 1 (coordCcInfB j J).1) x +
               pderiv a (sliceOp (pderiv j bumpEta) i k 3 0 (coordCcInfB j J).1) x) ^ 2) unitBall volume := fun j =>
            ((((((pderiv_contDiff a (sliceOp_contDiff (pderiv_contDiff j bumpEta_contDiff) (coordCcInfB j J).2.1 i k 0 3)).continuous).add
              (continuous_const.mul (pderiv_contDiff a (sliceOp_contDiff (pderiv_contDiff j bumpEta_contDiff) (coordCcInfB j J).2.1 i k 1 2)).continuous)).add
              (continuous_const.mul (pderiv_contDiff a (sliceOp_contDiff (pderiv_contDiff j bumpEta_contDiff) (coordCcInfB j J).2.1 i k 2 1)).continuous)).add
              (pderiv_contDiff a (sliceOp_contDiff (pderiv_contDiff j bumpEta_contDiff) (coordCcInfB j J).2.1 i k 3 0)).continuous).pow 2).continuousOn.integrableOn_compact
              (closedBallE_isCompact 1) |>.mono_set unitBall_subset_closedBallE
          have hmono_sum : ∫ x in unitBall,
              (pderiv a (fun y => (bogMWVal (fun z => ofE3 (J.1 z)) y).val i k) x) ^ 2 ≤
              ∫ x in unitBall, 3 * ∑ j : Fin 3,
                (pderiv a (sliceOp (pderiv j bumpEta) i k 0 3 (coordCcInfB j J).1) x +
                 3 * pderiv a (sliceOp (pderiv j bumpEta) i k 1 2 (coordCcInfB j J).1) x +
                 3 * pderiv a (sliceOp (pderiv j bumpEta) i k 2 1 (coordCcInfB j J).1) x +
                 pderiv a (sliceOp (pderiv j bumpEta) i k 3 0 (coordCcInfB j J).1) x) ^ 2 :=
            setIntegral_mono_on hint_mw
              ((integrable_finsetSum Finset.univ fun j _ => hint_j_sq j).const_mul 3)
              unitBall_measurableSet fun x _ => by
                rw [hpd_mw x, Fin.sum_univ_three, Fin.sum_univ_three]
                nlinarith [sq_nonneg ((pderiv a (sliceOp (pderiv 0 bumpEta) i k 0 3 (coordCcInfB 0 J).1) x +
                    3 * pderiv a (sliceOp (pderiv 0 bumpEta) i k 1 2 (coordCcInfB 0 J).1) x +
                    3 * pderiv a (sliceOp (pderiv 0 bumpEta) i k 2 1 (coordCcInfB 0 J).1) x +
                    pderiv a (sliceOp (pderiv 0 bumpEta) i k 3 0 (coordCcInfB 0 J).1) x) -
                    (pderiv a (sliceOp (pderiv 1 bumpEta) i k 0 3 (coordCcInfB 1 J).1) x +
                    3 * pderiv a (sliceOp (pderiv 1 bumpEta) i k 1 2 (coordCcInfB 1 J).1) x +
                    3 * pderiv a (sliceOp (pderiv 1 bumpEta) i k 2 1 (coordCcInfB 1 J).1) x +
                    pderiv a (sliceOp (pderiv 1 bumpEta) i k 3 0 (coordCcInfB 1 J).1) x)),
                  sq_nonneg ((pderiv a (sliceOp (pderiv 0 bumpEta) i k 0 3 (coordCcInfB 0 J).1) x +
                    3 * pderiv a (sliceOp (pderiv 0 bumpEta) i k 1 2 (coordCcInfB 0 J).1) x +
                    3 * pderiv a (sliceOp (pderiv 0 bumpEta) i k 2 1 (coordCcInfB 0 J).1) x +
                    pderiv a (sliceOp (pderiv 0 bumpEta) i k 3 0 (coordCcInfB 0 J).1) x) -
                    (pderiv a (sliceOp (pderiv 2 bumpEta) i k 0 3 (coordCcInfB 2 J).1) x +
                    3 * pderiv a (sliceOp (pderiv 2 bumpEta) i k 1 2 (coordCcInfB 2 J).1) x +
                    3 * pderiv a (sliceOp (pderiv 2 bumpEta) i k 2 1 (coordCcInfB 2 J).1) x +
                    pderiv a (sliceOp (pderiv 2 bumpEta) i k 3 0 (coordCcInfB 2 J).1) x)),
                  sq_nonneg ((pderiv a (sliceOp (pderiv 1 bumpEta) i k 0 3 (coordCcInfB 1 J).1) x +
                    3 * pderiv a (sliceOp (pderiv 1 bumpEta) i k 1 2 (coordCcInfB 1 J).1) x +
                    3 * pderiv a (sliceOp (pderiv 1 bumpEta) i k 2 1 (coordCcInfB 1 J).1) x +
                    pderiv a (sliceOp (pderiv 1 bumpEta) i k 3 0 (coordCcInfB 1 J).1) x) -
                    (pderiv a (sliceOp (pderiv 2 bumpEta) i k 0 3 (coordCcInfB 2 J).1) x +
                    3 * pderiv a (sliceOp (pderiv 2 bumpEta) i k 1 2 (coordCcInfB 2 J).1) x +
                    3 * pderiv a (sliceOp (pderiv 2 bumpEta) i k 2 1 (coordCcInfB 2 J).1) x +
                    pderiv a (sliceOp (pderiv 2 bumpEta) i k 3 0 (coordCcInfB 2 J).1) x))]
          rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ => hint_j_sq j] at hmono_sum
          refine hmono_sum.trans ?_
          unfold C_bogMW_entry
          rw [mul_assoc, Finset.sum_mul]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hj_le j) (by norm_num)

        have hfr_le : ∫ x in unitBall, (c_fr * pderiv a bumpEta x) ^ 2 ≤
            C_bogM_fr * ‖embedL2B J‖ ^ 2 := by
          have hc_le : |c_fr| ≤ ∫ y in unitBall, ‖J.1 y‖ := by
            have hcol : ∫ y : Vec 3, (y i * ofE3 (J.1 y) k + y k * ofE3 (J.1 y) i) =
                ∫ y in unitBall, (y i * ofE3 (J.1 y) k + y k * ofE3 (J.1 y) i) := by
              rw [← integral_indicator unitBall_measurableSet]
              refine integral_congr_ae (Eventually.of_forall fun y => ?_)
              by_cases hm : y ∈ unitBall
              · simp [Set.indicator_of_mem hm]
              · have hz : J.1 y = 0 := image_eq_zero_of_notMem_tsupport fun h => hm (J.2.2.2 h)
                simp [Set.indicator_of_notMem hm, hz]
            dsimp only [c_fr]
            rw [hcol, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            have hnorm_le : |∫ y in unitBall, (y i * ofE3 (J.1 y) k + y k * ofE3 (J.1 y) i)| ≤
                ∫ y in unitBall, 2 * ‖J.1 y‖ := by
              calc
                |∫ y in unitBall, (y i * ofE3 (J.1 y) k + y k * ofE3 (J.1 y) i)|
                    ≤ ∫ y in unitBall, |y i * ofE3 (J.1 y) k + y k * ofE3 (J.1 y) i| := by
                      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
                        (fun y => y i * ofE3 (J.1 y) k + y k * ofE3 (J.1 y) i)
                _ ≤ ∫ y in unitBall, 2 * ‖J.1 y‖ := by
                    have hl_int : IntegrableOn (fun y : Vec 3 => |y i * ofE3 (J.1 y) k + y k * ofE3 (J.1 y) i|)
                        unitBall volume :=
                      ((((continuous_apply i).mul ((coordCcInfB k J).2.1.continuous)).add
                        ((continuous_apply k).mul ((coordCcInfB i J).2.1.continuous))).abs.continuousOn.integrableOn_compact
                        (closedBallE_isCompact 1)).mono_set unitBall_subset_closedBallE
                    have hr_int : IntegrableOn (fun y : Vec 3 => 2 * ‖J.1 y‖) unitBall volume :=
                      ((J.2.1.continuous.norm.continuousOn.integrableOn_compact (closedBallE_isCompact 1)).mono_set
                        unitBall_subset_closedBallE).const_mul 2
                    refine setIntegral_mono_on hl_int hr_int unitBall_measurableSet fun y hy => ?_
                    have hy1 : euclNorm y < 1 := (mem_unitBall_iff_euclNorm y).mp hy
                    have hyi : |y i| ≤ 1 := (coord_abs_le_euclNorm y i).trans hy1.le
                    have hyk : |y k| ≤ 1 := (coord_abs_le_euclNorm y k).trans hy1.le
                    have hJi : |ofE3 (J.1 y) i| ≤ ‖J.1 y‖ := norm_apply_le_norm_euclVec (J.1 y) i
                    have hJk : |ofE3 (J.1 y) k| ≤ ‖J.1 y‖ := norm_apply_le_norm_euclVec (J.1 y) k
                    calc
                      |y i * ofE3 (J.1 y) k + y k * ofE3 (J.1 y) i|
                          ≤ |y i| * |ofE3 (J.1 y) k| + |y k| * |ofE3 (J.1 y) i| := by
                            simpa [abs_mul] using abs_add_le (y i * ofE3 (J.1 y) k) (y k * ofE3 (J.1 y) i)
                      _ ≤ 1 * ‖J.1 y‖ + 1 * ‖J.1 y‖ :=
                            add_le_add (mul_le_mul hyi hJk (abs_nonneg _) zero_le_one)
                              (mul_le_mul hyk hJi (abs_nonneg _) zero_le_one)
                      _ = 2 * ‖J.1 y‖ := by ring
            rw [integral_const_mul] at hnorm_le
            linarith
          have hc_sq : c_fr ^ 2 ≤ (volume unitBall).toReal * ‖embedL2B J‖ ^ 2 := by
            have h1 : c_fr ^ 2 ≤ (∫ y in unitBall, ‖J.1 y‖) ^ 2 := by
              rw [← sq_abs c_fr]; exact pow_le_pow_left₀ (abs_nonneg _) hc_le 2
            exact h1.trans (sq_integral_norm_unitBall_le J)
          have heta_eq : ∫ x in unitBall, (c_fr * pderiv a bumpEta x) ^ 2 =
              c_fr ^ 2 * ∫ x in unitBall, (pderiv a bumpEta x) ^ 2 := by
            simp_rw [mul_pow]; exact integral_const_mul _ _
          rw [heta_eq]
          have hIa_le : ∫ x in unitBall, (pderiv a bumpEta x) ^ 2 ≤
              ∑ c : Fin 3, ∫ x in unitBall, (pderiv c bumpEta x) ^ 2 :=
            Finset.single_le_sum
              (f := fun c : Fin 3 => ∫ x in unitBall, (pderiv c bumpEta x) ^ 2)
              (fun _ _ => setIntegral_nonneg unitBall_measurableSet fun _ _ => sq_nonneg _)
              (Finset.mem_univ a)
          have hIa_nn : 0 ≤ ∫ x in unitBall, (pderiv a bumpEta x) ^ 2 :=
            setIntegral_nonneg unitBall_measurableSet fun _ _ => sq_nonneg _
          have h1 := mul_le_mul hc_sq hIa_le hIa_nn (by positivity)
          unfold C_bogM_fr
          nlinarith [sq_nonneg ‖embedL2B J‖]

        have hint_u : IntegrableOn (fun x => ((u.1 x).val i k) ^ 2) unitBall volume :=
          (((Sym2Tensor.entryCLM i k).continuous.comp u.2.1.continuous).pow 2).continuousOn.integrableOn_compact
            (closedBallE_isCompact 1) |>.mono_set unitBall_subset_closedBallE
        have hint_mw : IntegrableOn (fun x =>
            (pderiv a (fun y => (bogMWVal (fun z => ofE3 (J.1 z)) y).val i k) x) ^ 2) unitBall volume :=
          (((pderiv_contDiff a ((Sym2Tensor.entryCLM i k).contDiff.comp
            (bogMWVal_contDiff (ofE3.contDiff.comp J.2.1)))).continuous.pow 2).continuousOn.integrableOn_compact
            (closedBallE_isCompact 1)).mono_set unitBall_subset_closedBallE
        have hint_fr : IntegrableOn (fun x => (c_fr * pderiv a bumpEta x) ^ 2) unitBall volume :=
          (((continuous_const.mul (pderiv_contDiff a bumpEta_contDiff).continuous).pow 2).continuousOn.integrableOn_compact
            (closedBallE_isCompact 1)).mono_set unitBall_subset_closedBallE
        have hmono : ∫ x in unitBall, ((u.1 x).val i k) ^ 2 ≤
            ∫ x in unitBall, 2 * ((pderiv a (fun y => (bogMWVal (fun z => ofE3 (J.1 z)) y).val i k) x) ^ 2 +
              (c_fr * pderiv a bumpEta x) ^ 2) :=
          setIntegral_mono_on hint_u ((hint_mw.add hint_fr).const_mul 2) unitBall_measurableSet fun x _ => by
            rw [hval x]
            set s := pderiv a (fun y => (bogMWVal (fun z => ofE3 (J.1 z)) y).val i k) x
            set t := c_fr * pderiv a bumpEta x
            nlinarith [sq_nonneg (s + t)]
        rw [integral_const_mul, integral_add hint_mw hint_fr] at hmono
        linarith
      calc
        ∑ i : Fin 3, ∑ k : Fin 3, ∫ x in unitBall, ((u.1 x).val i k) ^ 2
            ≤ ∑ _i : Fin 3, ∑ _k : Fin 3, (2 * (C_bogMW_entry + C_bogM_fr) * ‖embedL2B J‖ ^ 2) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hentry_le i k
        _ = 9 * (2 * (C_bogMW_entry + C_bogM_fr)) * ‖embedL2B J‖ ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num; ring
    calc
      ∑ a : Fin 3, ‖(embedH01 (bogM J)).1.d1 a‖ ^ 2
          ≤ ∑ _a : Fin 3, (9 * (2 * (C_bogMW_entry + C_bogM_fr)) * ‖embedL2B J‖ ^ 2) :=
            Finset.sum_le_sum fun a _ => hterm a
      _ = 27 * (2 * (C_bogMW_entry + C_bogM_fr)) * ‖embedL2B J‖ ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num; ring
  nlinarith [H1Space.homNorm_nonneg (embedH01 (bogM J)).1,
    mul_nonneg C_bogM_hom_pos.le (norm_nonneg (embedL2B J))]

def C_M_hom : ℝ := (1 / 2 : ℝ) * (1 + ‖traceRevInv‖) * C_bogM_hom
def C_M : ℝ := Real.sqrt 5 * C_M_hom

lemma C_M_hom_pos : 0 < C_M_hom := by
  unfold C_M_hom
  have := C_bogM_hom_pos
  have : 0 ≤ ‖traceRevInv‖ := norm_nonneg traceRevInv
  positivity

lemma C_M_pos : 0 < C_M := by
  unfold C_M
  exact mul_pos (Real.sqrt_pos.mpr (by norm_num)) C_M_hom_pos

theorem smoothSolverM_homNorm_le (J : CcInfB EuclVec) :
    H01.homNorm (embedH01 (smoothSolverM J)) ≤ C_M_hom * ‖embedL2B J‖ := by
  have htr_hom : H01.homNorm (embedH01 (smoothSolverM J)) ≤
      ((1 / 2 : ℝ) * (1 + ‖traceRevInv‖)) * H01.homNorm (embedH01 (bogM J)) := by
    have hsq : (H01.homNorm (embedH01 (smoothSolverM J))) ^ 2 ≤
        (((1 / 2 : ℝ) * (1 + ‖traceRevInv‖)) * H01.homNorm (embedH01 (bogM J))) ^ 2 := by
      rw [H01.homNorm, H1Space.homNorm_sq, H01.homNorm, mul_pow, H1Space.homNorm_sq, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      have hd1_eq : ∀ x : Vec 3, (pderivCcInfB a (smoothSolverM J)).1 x =
          ((1 / 2 : ℝ) • traceRevInv) ((pderivCcInfB a (bogM J)).1 x) := fun x => by
        change pderiv a (fun y => ((1 / 2 : ℝ) • traceRevInv) ((bogM J).1 y)) x = _
        exact pderiv_clm_comp ((1 / 2 : ℝ) • traceRevInv) (bogM J).2.1 a x
      have hL2_eq : ∀ u : CcInfB Sym2Tensor, ‖embedL2R3 u‖ ^ 2 = ∫ x : Vec 3, ‖u.1 x‖ ^ 2 := fun u => by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        exact integral_congr_ae ((embedL2R3_coeFn u).mono fun x hx => by
          dsimp only; rw [hx, real_inner_self_eq_norm_sq])
      change ‖embedL2R3 (pderivCcInfB a (smoothSolverM J))‖ ^ 2 ≤
        ((1 / 2 : ℝ) * (1 + ‖traceRevInv‖)) ^ 2 * ‖embedL2R3 (pderivCcInfB a (bogM J))‖ ^ 2
      rw [hL2_eq, hL2_eq, ← integral_const_mul]
      refine integral_mono
        (integrable_norm_sq_vec3 (pderivCcInfB a (smoothSolverM J)).2.1.continuous
          (pderivCcInfB a (smoothSolverM J)).2.2.1)
        ((integrable_norm_sq_vec3 (pderivCcInfB a (bogM J)).2.1.continuous
          (pderivCcInfB a (bogM J)).2.2.1).const_mul _)
        fun x => ?_
      rw [hd1_eq x]
      have hle : ‖((1 / 2 : ℝ) • traceRevInv) ((pderivCcInfB a (bogM J)).1 x)‖ ≤
          ((1 / 2 : ℝ) * (1 + ‖traceRevInv‖)) * ‖(pderivCcInfB a (bogM J)).1 x‖ := by
        change ‖(1 / 2 : ℝ) • traceRevInv ((pderivCcInfB a (bogM J)).1 x)‖ ≤ _
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        have h1 := traceRevInv.le_opNorm ((pderivCcInfB a (bogM J)).1 x)
        nlinarith [norm_nonneg ((pderivCcInfB a (bogM J)).1 x)]
      have := pow_le_pow_left₀ (norm_nonneg _) hle 2
      simpa [mul_pow] using this
    have hnn1 : 0 ≤ H01.homNorm (embedH01 (smoothSolverM J)) := H1Space.homNorm_nonneg _
    have hnn2 : 0 ≤ ((1 / 2 : ℝ) * (1 + ‖traceRevInv‖)) * H01.homNorm (embedH01 (bogM J)) :=
      mul_nonneg (by linarith [norm_nonneg traceRevInv]) (H1Space.homNorm_nonneg _)
    nlinarith
  calc
    H01.homNorm (embedH01 (smoothSolverM J))
        ≤ ((1 / 2 : ℝ) * (1 + ‖traceRevInv‖)) * H01.homNorm (embedH01 (bogM J)) := htr_hom
    _ ≤ ((1 / 2 : ℝ) * (1 + ‖traceRevInv‖)) * (C_bogM_hom * ‖embedL2B J‖) := by
        gcongr; exact bogM_homNorm_le J
    _ = C_M_hom * ‖embedL2B J‖ := by unfold C_M_hom; ring

theorem smoothSolverM_norm_le (J : CcInfB EuclVec) :
    ‖embedH01 (smoothSolverM J)‖ ≤ C_M * ‖embedL2B J‖ := by
  calc
    ‖embedH01 (smoothSolverM J)‖ ≤ Real.sqrt 5 * H01.homNorm (embedH01 (smoothSolverM J)) :=
      H01.norm_le_sqrt5_homNorm _
    _ ≤ Real.sqrt 5 * (C_M_hom * ‖embedL2B J‖) := by gcongr; exact smoothSolverM_homNorm_le J
    _ = C_M * ‖embedL2B J‖ := by unfold C_M; ring

end Gromov.Physics.Einstein.FlatCorrection
end
