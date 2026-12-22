module

public import MassGap.Infrared.Cornwall
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Real Filter Topology MeasureTheory
open scoped BigOperators
open Gromov.Physics Gromov.Physics.YangMills

namespace YMMassGap.Infrared

theorem transverse_plane_wave_magnetic_sq (k e : Vec 3)
    (horth : k ⬝ᵥ e = 0) (he : e ⬝ᵥ e = 1) :
    (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, (k i * e j - k j * e i) ^ 2 = k ⬝ᵥ k := by
  simp only [Fin.sum_univ_three, dotProduct] at horth he ⊢
  nlinarith [sq_nonneg (k 0 * e 0 + k 1 * e 1 + k 2 * e 2)]

theorem transverse_k_to_zero_incompatibility
    {ω rG rC : ℝ → ℝ} {μ μC Meff : ℝ} (hM : 0 < Meff)
    (hG : ∀ k > 0, |ω k - μ * k ^ 2| ≤ rG k)
    (hC : ∀ k > 0, |ω k - (Meff + μC * k ^ 2)| ≤ rC k) :
    (∀ k > 0, Meff - |μ - μC| * k ^ 2 ≤ rG k + rC k) ∧
    ¬ Tendsto (fun k => rG k + rC k) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hsep : ∀ k > 0, Meff - |μ - μC| * k ^ 2 ≤ rG k + rC k := by
    intro k hk
    have h1 := hG k hk
    have h2 := hC k hk
    have htri : |Meff + (μC - μ) * k ^ 2| ≤ rG k + rC k := by
      have hrew : Meff + (μC - μ) * k ^ 2 =
          (ω k - μ * k ^ 2) - (ω k - (Meff + μC * k ^ 2)) := by ring
      rw [hrew]
      exact (abs_sub _ _).trans (add_le_add h1 h2)
    have hlow : Meff - |μ - μC| * k ^ 2 ≤ |Meff + (μC - μ) * k ^ 2| := by
      have hle := le_abs_self (Meff + (μC - μ) * k ^ 2)
      have habs : (μ - μC) * k ^ 2 ≤ |μ - μC| * k ^ 2 :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg k)
      linarith
    exact hlow.trans htri
  refine ⟨hsep, fun hlim => ?_⟩
  have hlt : ∀ᶠ k in 𝓝[>] (0 : ℝ), rG k + rC k < Meff / 2 :=
    hlim.eventually (gt_mem_nhds (half_pos hM))
  have hsq : Tendsto (fun k : ℝ => |μ - μC| * k ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 : Tendsto (fun k : ℝ => k) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (h0.pow 2).const_mul |μ - μC|
  have hsmall : ∀ᶠ k in 𝓝[>] (0 : ℝ), |μ - μC| * k ^ 2 < Meff / 2 :=
    hsq.eventually (gt_mem_nhds (half_pos hM))
  have hcomb : ∀ᶠ k in 𝓝[>] (0 : ℝ), 0 < k ∧ rG k + rC k < Meff / 2 ∧ |μ - μC| * k ^ 2 < Meff / 2 := by
    filter_upwards [self_mem_nhdsWithin, hlt, hsmall] with k hk h1 h2
    exact ⟨hk, h1, h2⟩
  obtain ⟨k, hk, h1, h2⟩ := hcomb.exists
  linarith [hsep k hk]

def scaleField (lam : ℝ) (A : YMField 3 3) : YMField 3 3 :=
  fun x i a => lam * A (lam • x) i a

def fieldDeriv (A : YMField 3 3) (i j : Fin 3) (x : Vec 3) (a : Fin 3) : ℝ :=
  fderiv ℝ (fun y : Vec 3 => A y j a) x (eVec i)

def ymCurv3 (A : YMField 3 3) (x : Vec 3) (i j : Fin 3) : Vec 3 :=
  fieldStrengthVec (fieldDeriv A i j x) (fieldDeriv A j i x) (A x i) (A x j)

def magneticDensity3 (A : YMField 3 3) (x : Vec 3) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, (ymCurv3 A x i j a) ^ 2

def localMassDensity3 (A : YMField 3 3) (x : Vec 3) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ a : Fin 3, (A x i a) ^ 2

def magneticIntegral3 (A : YMField 3 3) : ℝ :=
  ∫ x : Vec 3, magneticDensity3 A x

def localMassIntegral3 (A : YMField 3 3) : ℝ :=
  ∫ x : Vec 3, localMassDensity3 A x

lemma localMassDensity3_nonneg (A : YMField 3 3) (x : Vec 3) : 0 ≤ localMassDensity3 A x := by
  unfold localMassDensity3
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => sq_nonneg _)

lemma fieldDeriv_scaleField (lam : ℝ) (A : YMField 3 3) (i j : Fin 3) (x : Vec 3) (a : Fin 3)
    (hdiff : DifferentiableAt ℝ (fun y : Vec 3 => A y j a) (lam • x)) :
    fieldDeriv (scaleField lam A) i j x a = lam ^ 2 * fieldDeriv A i j (lam • x) a := by
  unfold fieldDeriv scaleField
  have h1 : HasFDerivAt (fun y : Vec 3 => lam • y) (lam • ContinuousLinearMap.id ℝ (Vec 3)) x :=
    (hasFDerivAt_id x).const_smul lam
  have h2 : HasFDerivAt (fun y : Vec 3 => A (lam • y) j a)
      ((fderiv ℝ (fun y : Vec 3 => A y j a) (lam • x)).comp
        (lam • ContinuousLinearMap.id ℝ (Vec 3))) x :=
    hdiff.hasFDerivAt.comp x h1
  have h3 : HasFDerivAt (fun y : Vec 3 => lam * A (lam • y) j a)
      (lam • ((fderiv ℝ (fun y : Vec 3 => A y j a) (lam • x)).comp
        (lam • ContinuousLinearMap.id ℝ (Vec 3)))) x :=
    h2.const_mul lam
  rw [h3.fderiv]
  change lam * (fderiv ℝ (fun y => A y j a) (lam • x)) (lam • eVec i) =
    lam ^ 2 * (fderiv ℝ (fun y => A y j a) (lam • x)) (eVec i)
  rw [map_smul, smul_eq_mul]
  ring

theorem scaleField_curv (lam : ℝ) (A : YMField 3 3) (x : Vec 3) (i j : Fin 3)
    (hdiff : ∀ k a, DifferentiableAt ℝ (fun y : Vec 3 => A y k a) (lam • x)) :
    ∀ a, ymCurv3 (scaleField lam A) x i j a = lam ^ 2 * ymCurv3 A (lam • x) i j a := by
  intro a
  unfold ymCurv3 fieldStrengthVec
  rw [fieldDeriv_scaleField lam A i j x a (hdiff j a),
    fieldDeriv_scaleField lam A j i x a (hdiff i a)]
  fin_cases a <;> simp [scaleField, su2Bracket] <;> ring

lemma integral_comp_smul_vec3 {lam : ℝ} (hlam : 0 < lam) (f : Vec 3 → ℝ) :
    (∫ x : Vec 3, f (lam • x)) = lam⁻¹ ^ 3 * ∫ y : Vec 3, f y := by
  have h := Measure.integral_comp_smul (μ := (volume : Measure (Vec 3))) f lam
  rw [Module.finrank_fin_fun] at h
  simpa [abs_of_pos hlam, inv_pow, smul_eq_mul] using h

theorem scaleField_magnetic_integral {lam : ℝ} (hlam : 0 < lam) (A : YMField 3 3)
    (hdiff : ∀ k a, Differentiable ℝ (fun y : Vec 3 => A y k a)) :
    magneticIntegral3 (scaleField lam A) = lam * magneticIntegral3 A := by
  unfold magneticIntegral3
  have hpt : (fun x : Vec 3 => magneticDensity3 (scaleField lam A) x) =
      fun x : Vec 3 => lam ^ 4 * magneticDensity3 A (lam • x) := by
    funext x
    unfold magneticDensity3
    have hcurv := fun i j a => scaleField_curv lam A x i j (fun k b => hdiff k b (lam • x)) a
    simp_rw [hcurv, mul_pow, ← Finset.mul_sum]
    ring
  rw [hpt, integral_const_mul, integral_comp_smul_vec3 hlam]
  field_simp [hlam.ne']

theorem scaleField_l2_integral {lam : ℝ} (hlam : 0 < lam) (A : YMField 3 3) :
    localMassIntegral3 (scaleField lam A) = lam⁻¹ * localMassIntegral3 A := by
  unfold localMassIntegral3
  have hpt : (fun x : Vec 3 => localMassDensity3 (scaleField lam A) x) =
      fun x : Vec 3 => lam ^ 2 * localMassDensity3 A (lam • x) := by
    funext x
    unfold localMassDensity3 scaleField
    simp_rw [mul_pow, ← Finset.mul_sum]
    ring
  rw [hpt, integral_const_mul, integral_comp_smul_vec3 hlam]
  field_simp [hlam.ne']

def imagQ (v : Vec 3) : Fin 4 → ℝ
  | 0 => 0
  | 1 => v 0
  | 2 => v 1
  | 3 => v 2

def projIm (q : Fin 4 → ℝ) : Vec 3
  | 0 => q 1
  | 1 => q 2
  | 2 => q 3

def qnorm (q : Fin 4 → ℝ) : ℝ :=
  Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2)

lemma qnorm_nonneg (q : Fin 4 → ℝ) : 0 ≤ qnorm q := Real.sqrt_nonneg _

theorem qnorm_qmul (p q : Fin 4 → ℝ) : qnorm (SU2.qmul p q) = qnorm p * qnorm q := by
  unfold qnorm
  rw [← Real.sqrt_mul (by positivity)]
  congr 1
  simp only [SU2.qmul]
  ring

lemma qnorm_unit (g : SU2) : qnorm g.1 = 1 := by
  unfold qnorm; rw [g.2, Real.sqrt_one]

lemma qmul_assoc_raw (p q r : Fin 4 → ℝ) :
    SU2.qmul (SU2.qmul p q) r = SU2.qmul p (SU2.qmul q r) := by
  funext k; fin_cases k <;> simp [SU2.qmul] <;> ring

lemma qmul_add_right_raw (p q r : Fin 4 → ℝ) :
    SU2.qmul p (fun k => q k + r k) = fun k => SU2.qmul p q k + SU2.qmul p r k := by
  funext k; fin_cases k <;> simp [SU2.qmul] <;> ring

lemma qmul_qconj_cancel_raw (g : SU2) (q : Fin 4 → ℝ) :
    SU2.qmul g.1 (SU2.qmul (SU2.qconj g.1) q) = q := by
  have hg := g.2
  funext k
  fin_cases k
  · simp only [SU2.qmul, SU2.qconj]
    calc _ = (g.1 0 ^ 2 + g.1 1 ^ 2 + g.1 2 ^ 2 + g.1 3 ^ 2) * q 0 := by ring
      _ = q 0 := by rw [hg, one_mul]
  · simp only [SU2.qmul, SU2.qconj]
    calc _ = (g.1 0 ^ 2 + g.1 1 ^ 2 + g.1 2 ^ 2 + g.1 3 ^ 2) * q 1 := by ring
      _ = q 1 := by rw [hg, one_mul]
  · simp only [SU2.qmul, SU2.qconj]
    calc _ = (g.1 0 ^ 2 + g.1 1 ^ 2 + g.1 2 ^ 2 + g.1 3 ^ 2) * q 2 := by ring
      _ = q 2 := by rw [hg, one_mul]
  · simp only [SU2.qmul, SU2.qconj]
    calc _ = (g.1 0 ^ 2 + g.1 1 ^ 2 + g.1 2 ^ 2 + g.1 3 ^ 2) * q 3 := by ring
      _ = q 3 := by rw [hg, one_mul]

structure GaugeMap3 where
  val : Vec 3 → SU2
  smooth : ∀ k : Fin 4, ContDiff ℝ 1 (fun x : Vec 3 => (val x).1 k)

lemma GaugeMap3.diff (g : GaugeMap3) (k : Fin 4) :
    Differentiable ℝ (fun x : Vec 3 => (g.val x).1 k) :=
  (g.smooth k).differentiable one_ne_zero

def gaugeMapOne : GaugeMap3 where
  val := fun _ => 1
  smooth := fun _ => contDiff_const

def gaugeMapDeriv (g : GaugeMap3) (i : Fin 3) (x : Vec 3) : Fin 4 → ℝ :=
  fun k => fderiv ℝ (fun y : Vec 3 => (g.val y).1 k) x (eVec i)

lemma continuous_gaugeMapDeriv (g : GaugeMap3) (i : Fin 3) (k : Fin 4) :
    Continuous (fun x : Vec 3 => gaugeMapDeriv g i x k) := by
  unfold gaugeMapDeriv
  exact ((g.smooth k).continuous_fderiv one_ne_zero).clm_apply continuous_const

def scaleGaugeMap (lam : ℝ) (g : GaugeMap3) : GaugeMap3 where
  val := fun x => g.val (lam • x)
  smooth := fun k => (g.smooth k).comp (contDiff_id.const_smul lam)

def gaugeTransform3 (g : GaugeMap3) (A : YMField 3 3) : YMField 3 3 :=
  fun x i =>
    let qA : Fin 4 → ℝ := fun k => (1 / 2 : ℝ) * imagQ (A x i) k
    let qConj := SU2.qmul (SU2.qconj (g.val x).1) (SU2.qmul qA (g.val x).1)
    let qMaurer := SU2.qmul (SU2.qconj (g.val x).1) (gaugeMapDeriv g i x)
    fun a => 2 * projIm (fun k => qConj k + qMaurer k) a

lemma gaugeTransform3_one (A : YMField 3 3) : gaugeTransform3 gaugeMapOne A = A := by
  funext x i a
  have hderiv0 : ∀ k, gaugeMapDeriv gaugeMapOne i x k = 0 := by
    intro k; unfold gaugeMapDeriv gaugeMapOne; simp
  unfold gaugeTransform3
  fin_cases a <;>
    (simp only [projIm, SU2.qmul, SU2.qconj, imagQ, hderiv0];
     simp [gaugeMapOne, SU2.qone, su2_one_val])

lemma gaugeMapDeriv_scale (lam : ℝ) (g : GaugeMap3) (i : Fin 3) (x : Vec 3) (k : Fin 4) :
    gaugeMapDeriv (scaleGaugeMap lam g) i x k = lam * gaugeMapDeriv g i (lam • x) k := by
  unfold gaugeMapDeriv scaleGaugeMap
  change fderiv ℝ ((fun y : Vec 3 => (g.val y).1 k) ∘ (fun y : Vec 3 => lam • y)) x (eVec i) =
    lam * fderiv ℝ (fun y : Vec 3 => (g.val y).1 k) (lam • x) (eVec i)
  have h1 : HasFDerivAt (fun y : Vec 3 => lam • y) (lam • ContinuousLinearMap.id ℝ (Vec 3)) x :=
    (hasFDerivAt_id x).const_smul lam
  have h2 := (g.diff k (lam • x)).hasFDerivAt.comp x h1
  rw [h2.fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  change (fderiv ℝ (fun y : Vec 3 => (g.val y).1 k) (lam • x)) (lam • eVec i) =
    lam * (fderiv ℝ (fun y : Vec 3 => (g.val y).1 k) (lam • x)) (eVec i)
  rw [map_smul, smul_eq_mul]

theorem gaugeTransform3_scale (lam : ℝ) (g : GaugeMap3) (A : YMField 3 3) :
    gaugeTransform3 (scaleGaugeMap lam g) (scaleField lam A) =
      scaleField lam (gaugeTransform3 g A) := by
  funext x i a
  unfold gaugeTransform3 scaleField
  have hd : ∀ k, gaugeMapDeriv (scaleGaugeMap lam g) i x k =
      lam * gaugeMapDeriv g i (lam • x) k := gaugeMapDeriv_scale lam g i x
  fin_cases a <;>
    (simp only [projIm, SU2.qmul, SU2.qconj, imagQ, hd];
     simp only [scaleGaugeMap]; ring)

def AdmissibleGauge (A : YMField 3 3) (g : GaugeMap3) : Prop :=
  Integrable (localMassDensity3 (gaugeTransform3 g A))

lemma admissibleGauge_scale_iff {lam : ℝ} (hlam : 0 < lam) (A : YMField 3 3) (g : GaugeMap3) :
    AdmissibleGauge (scaleField lam A) (scaleGaugeMap lam g) ↔ AdmissibleGauge A g := by
  unfold AdmissibleGauge
  rw [gaugeTransform3_scale]
  change Integrable (fun x : Vec 3 => localMassDensity3 (scaleField lam (gaugeTransform3 g A)) x)
      volume ↔ Integrable (localMassDensity3 (gaugeTransform3 g A)) volume
  have hpt : (fun x : Vec 3 => localMassDensity3 (scaleField lam (gaugeTransform3 g A)) x) =
      fun x : Vec 3 => lam ^ 2 * localMassDensity3 (gaugeTransform3 g A) (lam • x) := by
    funext x
    unfold localMassDensity3 scaleField
    simp_rw [mul_pow, ← Finset.mul_sum]
    ring
  rw [hpt, integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (sq_pos_of_pos hlam).ne')]
  exact integrable_comp_smul_iff (μ := (volume : Measure (Vec 3)))
    (localMassDensity3 (gaugeTransform3 g A)) hlam.ne'

lemma sInf_image_mul_left_pos {c : ℝ} (hc : 0 < c) (S : Set ℝ) :
    sInf ((fun s => c * s) '' S) = c * sInf S := by
  by_cases hne : S.Nonempty
  · by_cases hbdd : BddBelow S
    · have hne' : ((fun s => c * s) '' S).Nonempty := hne.image _
      have hbdd' : BddBelow ((fun s => c * s) '' S) := by
        obtain ⟨b, hb⟩ := hbdd
        refine ⟨c * b, ?_⟩
        rintro _ ⟨s, hs, rfl⟩
        exact mul_le_mul_of_nonneg_left (hb hs) hc.le
      refine le_antisymm ?_ ?_
      · rw [← div_le_iff₀' hc]
        refine le_csInf hne fun s hs => ?_
        rw [div_le_iff₀' hc]
        exact csInf_le hbdd' ⟨s, hs, rfl⟩
      · refine le_csInf hne' ?_
        rintro _ ⟨s, hs, rfl⟩
        exact mul_le_mul_of_nonneg_left (csInf_le hbdd hs) hc.le
    · have hnbdd' : ¬ BddBelow ((fun s => c * s) '' S) := by
        intro ⟨b, hb⟩
        apply hbdd
        refine ⟨b / c, fun s hs => ?_⟩
        rw [div_le_iff₀' hc]
        exact hb ⟨s, hs, rfl⟩
      rw [Real.sInf_of_not_bddBelow hnbdd', Real.sInf_of_not_bddBelow hbdd, mul_zero]
  · rw [not_nonempty_iff_eq_empty] at hne
    rw [hne, image_empty, Real.sInf_empty, mul_zero]

def gaugeReducedInf (A : YMField 3 3) : ℝ :=
  sInf { r : ℝ | ∃ g : GaugeMap3, AdmissibleGauge A g ∧
    r = localMassIntegral3 (gaugeTransform3 g A) }

theorem scaleField_gauge_reduced_inf {lam : ℝ} (hlam : 0 < lam) (A : YMField 3 3) :
    gaugeReducedInf (scaleField lam A) = lam⁻¹ * gaugeReducedInf A := by
  unfold gaugeReducedInf
  have hset :
      { r : ℝ | ∃ g : GaugeMap3, AdmissibleGauge (scaleField lam A) g ∧
          r = localMassIntegral3 (gaugeTransform3 g (scaleField lam A)) } =
      (fun s => lam⁻¹ * s) ''
        { s : ℝ | ∃ h : GaugeMap3, AdmissibleGauge A h ∧
          s = localMassIntegral3 (gaugeTransform3 h A) } := by
    ext r
    simp only [mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨g, hadm, rfl⟩
      have hsc : scaleGaugeMap lam (scaleGaugeMap lam⁻¹ g) = g := by
        cases g with | mk val smooth =>
        simp only [scaleGaugeMap, GaugeMap3.mk.injEq]
        funext x; congr 1
        rw [smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
      have hadm' : AdmissibleGauge A (scaleGaugeMap lam⁻¹ g) := by
        rw [← admissibleGauge_scale_iff hlam, hsc]
        exact hadm
      refine ⟨localMassIntegral3 (gaugeTransform3 (scaleGaugeMap lam⁻¹ g) A),
        ⟨scaleGaugeMap lam⁻¹ g, hadm', rfl⟩, ?_⟩
      rw [← scaleField_l2_integral hlam, ← gaugeTransform3_scale, hsc]
    · rintro ⟨s, ⟨h, hadm, rfl⟩, rfl⟩
      refine ⟨scaleGaugeMap lam h, (admissibleGauge_scale_iff hlam A h).mpr hadm, ?_⟩
      rw [gaugeTransform3_scale, scaleField_l2_integral hlam]
  rw [hset, sInf_image_mul_left_pos (inv_pos.mpr hlam)]

lemma qnorm_sub_one_sq (U : SU2) :
    qnorm (fun k => U.1 k - SU2.qone k) ^ 2 = 2 * (1 - SU2.normTrace U) := by
  have hU := U.2
  have hnn : 0 ≤ (U.1 0 - 1) ^ 2 + (U.1 1 - 0) ^ 2 + (U.1 2 - 0) ^ 2 + (U.1 3 - 0) ^ 2 := by
    positivity
  simp only [qnorm, SU2.qone, SU2.normTrace]
  rw [Real.sq_sqrt hnn]
  linarith

lemma qnorm_add_le (p q : Fin 4 → ℝ) : qnorm (fun k => p k + q k) ≤ qnorm p + qnorm q := by
  unfold qnorm
  dsimp only
  have hp : 0 ≤ p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 := by positivity
  have hq : 0 ≤ q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 := by positivity
  have hcs : (p 0 * q 0 + p 1 * q 1 + p 2 * q 2 + p 3 * q 3) ^ 2 ≤
      (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) * (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2) := by
    nlinarith [sq_nonneg (p 0 * q 1 - p 1 * q 0), sq_nonneg (p 0 * q 2 - p 2 * q 0),
      sq_nonneg (p 0 * q 3 - p 3 * q 0), sq_nonneg (p 1 * q 2 - p 2 * q 1),
      sq_nonneg (p 1 * q 3 - p 3 * q 1), sq_nonneg (p 2 * q 3 - p 3 * q 2)]
  have hdot : p 0 * q 0 + p 1 * q 1 + p 2 * q 2 + p 3 * q 3 ≤
      Real.sqrt (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) *
      Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2) := by
    rw [← Real.sqrt_mul hp]
    exact Real.le_sqrt_of_sq_le hcs
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [add_sq (Real.sqrt _), Real.sq_sqrt hp, Real.sq_sqrt hq]
  linarith

lemma qnorm_sub_triangle (p q r : Fin 4 → ℝ) :
    qnorm (fun k => p k - r k) ≤ qnorm (fun k => p k - q k) + qnorm (fun k => q k - r k) := by
  have heq : (fun k => p k - r k) = fun k => (p k - q k) + (q k - r k) := by
    funext k; ring
  rw [heq]
  exact qnorm_add_le _ _

lemma qnorm_mul_sub_one_le (U V : SU2) :
    qnorm (fun k => (U * V).1 k - SU2.qone k) ≤
      qnorm (fun k => U.1 k - SU2.qone k) + qnorm (fun k => V.1 k - SU2.qone k) := by
  have hdecomp : (fun k => (U * V).1 k - SU2.qone k) =
      fun k => SU2.qmul U.1 (fun j => V.1 j - SU2.qone j) k + (U.1 k - SU2.qone k) := by
    funext k
    fin_cases k <;> simp [su2_mul_val, SU2.qmul, SU2.qone] <;> ring
  rw [hdecomp]
  have htri := qnorm_add_le (SU2.qmul U.1 (fun j => V.1 j - SU2.qone j)) (fun k => U.1 k - SU2.qone k)
  rw [qnorm_qmul, qnorm_unit, one_mul] at htri
  linarith

theorem lattice_plaquette_survives_gauge_reduction (U0 U1 U2 U3 g0 g1 g2 g3 : SU2) :
    1 - SU2.normTrace (U0 * U1 * U2 * U3) ≤
      4 * ((1 - SU2.normTrace (g0 * U0 * g1⁻¹)) + (1 - SU2.normTrace (g1 * U1 * g2⁻¹)) +
           (1 - SU2.normTrace (g2 * U2 * g3⁻¹)) + (1 - SU2.normTrace (g3 * U3 * g0⁻¹))) := by
  set V0 := g0 * U0 * g1⁻¹
  set V1 := g1 * U1 * g2⁻¹
  set V2 := g2 * U2 * g3⁻¹
  set V3 := g3 * U3 * g0⁻¹
  have hprod : V0 * V1 * V2 * V3 = g0 * (U0 * U1 * U2 * U3) * g0⁻¹ := by
    dsimp only [V0, V1, V2, V3]; group
  have htr : SU2.normTrace (V0 * V1 * V2 * V3) = SU2.normTrace (U0 * U1 * U2 * U3) := by
    rw [hprod, SU2.normTrace_conj]
  rw [← htr]
  have h1 := qnorm_mul_sub_one_le (V0 * V1 * V2) V3
  have h2 := qnorm_mul_sub_one_le (V0 * V1) V2
  have h3 := qnorm_mul_sub_one_le V0 V1
  set d := qnorm (fun k => (V0 * V1 * V2 * V3).1 k - SU2.qone k)
  set d0 := qnorm (fun k => V0.1 k - SU2.qone k)
  set d1 := qnorm (fun k => V1.1 k - SU2.qone k)
  set d2 := qnorm (fun k => V2.1 k - SU2.qone k)
  set d3 := qnorm (fun k => V3.1 k - SU2.qone k)
  have hsum : d ≤ d0 + d1 + d2 + d3 := by linarith
  have hsq : d ^ 2 ≤ (d0 + d1 + d2 + d3) ^ 2 :=
    pow_le_pow_left₀ (qnorm_nonneg _) hsum 2
  have hcs4 : (d0 + d1 + d2 + d3) ^ 2 ≤ 4 * (d0 ^ 2 + d1 ^ 2 + d2 ^ 2 + d3 ^ 2) := by
    nlinarith [sq_nonneg (d0 - d1), sq_nonneg (d0 - d2), sq_nonneg (d0 - d3),
      sq_nonneg (d1 - d2), sq_nonneg (d1 - d3), sq_nonneg (d2 - d3)]
  have hsq_le : d ^ 2 ≤ 4 * (d0 ^ 2 + d1 ^ 2 + d2 ^ 2 + d3 ^ 2) := hsq.trans hcs4
  dsimp only [d, d0, d1, d2, d3] at hsq_le
  rw [qnorm_sub_one_sq, qnorm_sub_one_sq, qnorm_sub_one_sq, qnorm_sub_one_sq, qnorm_sub_one_sq]
    at hsq_le
  linarith

theorem holonomy_segment_bound {a b : ℝ} (hab : a ≤ b)
    {H B : ℝ → Fin 4 → ℝ}
    (hunit : ∀ s ∈ Icc a b, qnorm (H s) = 1)
    (hderiv : ∀ s ∈ Icc a b, ∀ k : Fin 4, HasDerivAt (fun t => H t k) (SU2.qmul (H s) (B s) k) s)
    (hcont : ContinuousOn (fun s => SU2.qmul (H s) (B s)) (Icc a b)) :
    qnorm (fun k => H b k - H a k) ≤ ∫ s in a..b, qnorm (B s) := by
  let D : ℝ → EuclideanSpace ℝ (Fin 4) := fun s => WithLp.toLp 2 (SU2.qmul (H s) (B s))
  let diff : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (fun k => H b k - H a k)
  have hnorm_eq : ∀ q : Fin 4 → ℝ, ‖(WithLp.toLp 2 q : EuclideanSpace ℝ (Fin 4))‖ = qnorm q := by
    intro q
    rw [EuclideanSpace.norm_eq]
    unfold qnorm
    simp [Fin.sum_univ_four]
  have hD_cont : ContinuousOn D (Icc a b) :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp_continuousOn hcont
  have hD_int : IntervalIntegrable D volume a b :=
    hD_cont.intervalIntegrable_of_Icc hab
  have hftc : ∫ s in a..b, D s = diff := by
    ext k
    have hproj : (∫ s in a..b, D s) k = ∫ s in a..b, (D s) k := by
      let ev : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj k
      simpa [ev] using (ev.intervalIntegral_comp_comm hD_int).symm
    rw [hproj]
    have hcont_k : ContinuousOn (fun s => SU2.qmul (H s) (B s) k) (Icc a b) :=
      (continuous_apply k).comp_continuousOn hcont
    have hint_k : IntervalIntegrable (fun s => SU2.qmul (H s) (B s) k) volume a b :=
      hcont_k.intervalIntegrable_of_Icc hab
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => by
        rw [uIcc_of_le hab] at hs
        exact hderiv s hs k) hint_k
  have hle := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hab (f := D)
  rw [hftc] at hle
  dsimp only [diff] at hle
  rw [hnorm_eq] at hle
  refine hle.trans (le_of_eq ?_)
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le hab] at hs
  dsimp only [D]
  rw [hnorm_eq, qnorm_qmul, hunit s hs, one_mul]

def bumpPhi1 : ContDiffBump (5 / 8 : ℝ) where
  rIn := 1 / 16
  rOut := 1 / 8
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def bumpEta1 : ContDiffBump (1 / 4 : ℝ) where
  rIn := 1 / 4
  rOut := 3 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def bumpEta2 : ContDiffBump (3 / 2 : ℝ) where
  rIn := 1
  rOut := 5 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def bumpPhi2 : ContDiffBump (7 / 8 : ℝ) where
  rIn := 1 / 16
  rOut := 1 / 8
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def bumpEtaZ : ContDiffBump (1 / 4 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

lemma bumpPhi1_int_pos : 0 < ∫ x in (0 : ℝ)..2, bumpPhi1 x := by
  have hcont : Continuous (fun x : ℝ => bumpPhi1 x) := bumpPhi1.continuous
  have h1 : (1 / 8 : ℝ) ≤ ∫ x in (9 / 16 : ℝ)..(11 / 16 : ℝ), bumpPhi1 x := by
    have heq : ∀ x ∈ uIcc (9 / 16 : ℝ) (11 / 16 : ℝ), bumpPhi1 x = 1 := by
      intro x hx
      rw [uIcc_of_le (by norm_num : (9 / 16 : ℝ) ≤ 11 / 16)] at hx
      apply bumpPhi1.one_of_mem_closedBall
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      dsimp only [bumpPhi1]; constructor <;> linarith [hx.1, hx.2]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  have h2 : ∫ x in (9 / 16 : ℝ)..(11 / 16 : ℝ), bumpPhi1 x ≤ ∫ x in (0 : ℝ)..2, bumpPhi1 x := by
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 (9 / 16))
      (hcont.intervalIntegrable (μ := volume) (9 / 16) (11 / 16))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 (11 / 16))
      (hcont.intervalIntegrable (μ := volume) (11 / 16) 2)
    have hnn1 : 0 ≤ ∫ x in (0 : ℝ)..(9 / 16 : ℝ), bumpPhi1 x :=
      intervalIntegral.integral_nonneg (by norm_num) fun x _ => bumpPhi1.nonneg
    have hnn2 : 0 ≤ ∫ x in (11 / 16 : ℝ)..2, bumpPhi1 x :=
      intervalIntegral.integral_nonneg (by norm_num) fun x _ => bumpPhi1.nonneg
    linarith
  linarith

lemma bumpPhi2_int_pos : 0 < ∫ y in (0 : ℝ)..2, bumpPhi2 y := by
  have hcont : Continuous (fun y : ℝ => bumpPhi2 y) := bumpPhi2.continuous
  have h1 : (1 / 8 : ℝ) ≤ ∫ y in (13 / 16 : ℝ)..(15 / 16 : ℝ), bumpPhi2 y := by
    have heq : ∀ y ∈ uIcc (13 / 16 : ℝ) (15 / 16 : ℝ), bumpPhi2 y = 1 := by
      intro y hy
      rw [uIcc_of_le (by norm_num : (13 / 16 : ℝ) ≤ 15 / 16)] at hy
      apply bumpPhi2.one_of_mem_closedBall
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      dsimp only [bumpPhi2]; constructor <;> linarith [hy.1, hy.2]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  have h2 : ∫ y in (13 / 16 : ℝ)..(15 / 16 : ℝ), bumpPhi2 y ≤ ∫ y in (0 : ℝ)..2, bumpPhi2 y := by
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 (13 / 16))
      (hcont.intervalIntegrable (μ := volume) (13 / 16) (15 / 16))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 (15 / 16))
      (hcont.intervalIntegrable (μ := volume) (15 / 16) 2)
    have hnn1 : 0 ≤ ∫ y in (0 : ℝ)..(13 / 16 : ℝ), bumpPhi2 y :=
      intervalIntegral.integral_nonneg (by norm_num) fun y _ => bumpPhi2.nonneg
    have hnn2 : 0 ≤ ∫ y in (15 / 16 : ℝ)..2, bumpPhi2 y :=
      intervalIntegral.integral_nonneg (by norm_num) fun y _ => bumpPhi2.nonneg
    linarith
  linarith

def normPhi1 (x : ℝ) : ℝ := (Real.pi / ∫ t in (0 : ℝ)..2, bumpPhi1 t) * bumpPhi1 x
def normPhi2 (y : ℝ) : ℝ := (Real.pi / ∫ t in (0 : ℝ)..2, bumpPhi2 t) * bumpPhi2 y

def noncommProfile : YMField 3 3 :=
  fun p i a =>
    if i = 0 ∧ a = 0 then normPhi1 (p 0) * bumpEta1 (p 1) * bumpEtaZ (p 2)
    else if i = 1 ∧ a = 1 then bumpEta2 (p 0) * normPhi2 (p 1) * bumpEtaZ (p 2)
    else 0

theorem noncommProfile_smooth_and_noncommuting :
    (∀ i a, ContDiff ℝ (⊤ : ℕ∞) (fun p : Vec 3 => noncommProfile p i a)) ∧
    (∀ p : Vec 3, (∃ k, p k ∉ Icc (-1 : ℝ) 3) → ∀ i a, noncommProfile p i a = 0) ∧
    su2Bracket (noncommProfile ![5 / 8, 7 / 8, 1 / 4] 0)
      (noncommProfile ![5 / 8, 7 / 8, 1 / 4] 1) 2 ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i a
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : Vec 3 => normPhi1 (p 0) * bumpEta1 (p 1) * bumpEtaZ (p 2)) := by
      have hp0 : ContDiff ℝ (⊤ : ℕ∞) (fun p : Vec 3 => p 0) := contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0
      have hp1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : Vec 3 => p 1) := contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1
      have hp2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : Vec 3 => p 2) := contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2
      exact ((contDiff_const.mul (bumpPhi1.contDiff.comp hp0)).mul
        (bumpEta1.contDiff.comp hp1)).mul (bumpEtaZ.contDiff.comp hp2)
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : Vec 3 => bumpEta2 (p 0) * normPhi2 (p 1) * bumpEtaZ (p 2)) := by
      have hp0 : ContDiff ℝ (⊤ : ℕ∞) (fun p : Vec 3 => p 0) := contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0
      have hp1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : Vec 3 => p 1) := contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1
      have hp2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : Vec 3 => p 2) := contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2
      exact ((bumpEta2.contDiff.comp hp0).mul
        (contDiff_const.mul (bumpPhi2.contDiff.comp hp1))).mul (bumpEtaZ.contDiff.comp hp2)
    unfold noncommProfile
    by_cases h00 : i = 0 ∧ a = 0
    · simpa [h00] using h1
    · by_cases h11 : i = 1 ∧ a = 1
      · simpa [h00, h11] using h2
      · simpa [h00, h11] using contDiff_const
  · intro p ⟨k, hk⟩ i a
    have hphi1 : ∀ x, x ∉ Icc (-1 : ℝ) 3 → bumpPhi1 x = 0 := fun x hx =>
      bumpPhi1.zero_of_le_dist (by
        rw [Real.dist_eq]; dsimp only [bumpPhi1]
        simp only [mem_Icc, not_and_or, not_le] at hx
        rcases hx with h | h <;> [rw [abs_of_neg (by linarith)]; rw [abs_of_pos (by linarith)]] <;> linarith)
    have heta1 : ∀ y, y ∉ Icc (-1 : ℝ) 3 → bumpEta1 y = 0 := fun y hy =>
      bumpEta1.zero_of_le_dist (by
        rw [Real.dist_eq]; dsimp only [bumpEta1]
        simp only [mem_Icc, not_and_or, not_le] at hy
        rcases hy with h | h <;> [rw [abs_of_neg (by linarith)]; rw [abs_of_pos (by linarith)]] <;> linarith)
    have heta2 : ∀ x, x ∉ Icc (-1 : ℝ) 3 → bumpEta2 x = 0 := fun x hx =>
      bumpEta2.zero_of_le_dist (by
        rw [Real.dist_eq]; dsimp only [bumpEta2]
        simp only [mem_Icc, not_and_or, not_le] at hx
        rcases hx with h | h <;> [rw [abs_of_neg (by linarith)]; rw [abs_of_pos (by linarith)]] <;> linarith)
    have hphi2 : ∀ y, y ∉ Icc (-1 : ℝ) 3 → bumpPhi2 y = 0 := fun y hy =>
      bumpPhi2.zero_of_le_dist (by
        rw [Real.dist_eq]; dsimp only [bumpPhi2]
        simp only [mem_Icc, not_and_or, not_le] at hy
        rcases hy with h | h <;> [rw [abs_of_neg (by linarith)]; rw [abs_of_pos (by linarith)]] <;> linarith)
    have hetaz : ∀ z, z ∉ Icc (-1 : ℝ) 3 → bumpEtaZ z = 0 := fun z hz =>
      bumpEtaZ.zero_of_le_dist (by
        rw [Real.dist_eq]; dsimp only [bumpEtaZ]
        simp only [mem_Icc, not_and_or, not_le] at hz
        rcases hz with h | h <;> [rw [abs_of_neg (by linarith)]; rw [abs_of_pos (by linarith)]] <;> linarith)
    unfold noncommProfile normPhi1 normPhi2
    fin_cases k
    · simp only [hphi1 (p 0) hk, heta2 (p 0) hk, mul_zero, zero_mul, ite_self]
    · simp only [heta1 (p 1) hk, hphi2 (p 1) hk, mul_zero, zero_mul, ite_self]
    · simp only [hetaz (p 2) hk, mul_zero, ite_self]
  · simp only [su2Bracket, noncommProfile, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue, and_self, ↓reduceIte, zero_ne_one, one_ne_zero,
      and_false, false_and, mul_zero, sub_zero]
    have hp1 : bumpPhi1 (5 / 8 : ℝ) = 1 :=
      bumpPhi1.one_of_mem_closedBall (by simp [bumpPhi1])
    have he1 : 0 < bumpEta1 (7 / 8 : ℝ) :=
      bumpEta1.pos_of_mem_ball (by rw [Metric.mem_ball, Real.dist_eq]; dsimp only [bumpEta1]; norm_num)
    have he2 : bumpEta2 (5 / 8 : ℝ) = 1 :=
      bumpEta2.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq]; dsimp only [bumpEta2]; norm_num)
    have hp2 : bumpPhi2 (7 / 8 : ℝ) = 1 :=
      bumpPhi2.one_of_mem_closedBall (by simp [bumpPhi2])
    have hez : bumpEtaZ (1 / 4 : ℝ) = 1 :=
      bumpEtaZ.one_of_mem_closedBall (by simp [bumpEtaZ])
    have hc1 : 0 < normPhi1 (5 / 8 : ℝ) := by
      unfold normPhi1; rw [hp1, mul_one]
      exact div_pos Real.pi_pos bumpPhi1_int_pos
    have hc2 : 0 < normPhi2 (7 / 8 : ℝ) := by
      unfold normPhi2; rw [hp2, mul_one]
      exact div_pos Real.pi_pos bumpPhi2_int_pos
    rw [he2, hez, mul_one, one_mul, mul_one]
    exact (mul_pos (mul_pos hc1 he1) hc2).ne'

lemma noncommProfile_admissible_one : AdmissibleGauge noncommProfile gaugeMapOne := by
  unfold AdmissibleGauge
  rw [gaugeTransform3_one]
  have hcont : Continuous (localMassDensity3 noncommProfile) := by
    have hA : ∀ i a, Continuous (fun p : Vec 3 => noncommProfile p i a) :=
      fun i a => (noncommProfile_smooth_and_noncommuting.1 i a).continuous
    unfold localMassDensity3
    simp only [Fin.sum_univ_three]
    fun_prop
  have hsupp : HasCompactSupport (localMassDensity3 noncommProfile) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_univ_pi fun _ : Fin 3 => isCompact_Icc (a := (-1 : ℝ)) (b := 3)) ?_
    intro p hp
    simp only [Function.mem_support, ne_eq] at hp
    intro k _
    by_contra hk
    apply hp
    unfold localMassDensity3
    have hz := noncommProfile_smooth_and_noncommuting.2.1 p ⟨k, hk⟩
    simp [hz]
  exact hcont.integrable_of_hasCompactSupport hsupp

lemma continuous_gaugeTransform3_noncomm (g : GaugeMap3) (i : Fin 3) (a : Fin 3) :
    Continuous (fun p : Vec 3 => gaugeTransform3 g noncommProfile p i a) := by
  have hA := fun j b => (noncommProfile_smooth_and_noncommuting.1 j b).continuous
  have hg : ∀ k : Fin 4, Continuous (fun p : Vec 3 => (g.val p).1 k) :=
    fun k => (g.smooth k).continuous
  have hdg : ∀ k : Fin 4, Continuous (fun p : Vec 3 => gaugeMapDeriv g i p k) :=
    fun k => continuous_gaugeMapDeriv g i k
  unfold gaugeTransform3
  fin_cases a <;>
    simp only [projIm, SU2.qmul, SU2.qconj, imagQ] <;>
    fun_prop

lemma gauge_transport_ode (g : GaugeMap3) (H0 : ℝ → Fin 4 → ℝ) (p : ℝ → Vec 3) (i : Fin 3) (s : ℝ)
    (hH0 : ∀ k, HasDerivAt (fun t => H0 t k)
      (SU2.qmul (H0 s) (fun j => (1 / 2 : ℝ) * imagQ (noncommProfile (p s) i) j) k) s)
    (hp : HasDerivAt p (eVec i) s) :
    ∀ k, HasDerivAt (fun t => SU2.qmul (H0 t) (g.val (p t)).1 k)
      (SU2.qmul (SU2.qmul (H0 s) (g.val (p s)).1)
        (fun j => (1 / 2 : ℝ) * imagQ (gaugeTransform3 g noncommProfile (p s) i) j) k) s := by
  intro k
  have hg_d : ∀ j : Fin 4, HasDerivAt (fun t => (g.val (p t)).1 j) (gaugeMapDeriv g i (p s) j) s := by
    intro j
    exact (g.diff j (p s)).hasFDerivAt.comp_hasDerivAt s hp
  have hraw : HasDerivAt (fun t => SU2.qmul (H0 t) (g.val (p t)).1 k)
      (SU2.qmul (SU2.qmul (H0 s) (fun j => (1 / 2 : ℝ) * imagQ (noncommProfile (p s) i) j))
        (g.val (p s)).1 k +
       SU2.qmul (H0 s) (gaugeMapDeriv g i (p s)) k) s := by
    fin_cases k <;> simp only [SU2.qmul]
    · convert (((hH0 0).mul (hg_d 0)).sub ((hH0 1).mul (hg_d 1))).sub
        ((hH0 2).mul (hg_d 2)) |>.sub ((hH0 3).mul (hg_d 3)) using 1
      simp only [SU2.qmul]; ring
    · convert (((hH0 0).mul (hg_d 1)).add ((hH0 1).mul (hg_d 0))).add
        ((hH0 2).mul (hg_d 3)) |>.sub ((hH0 3).mul (hg_d 2)) using 1
      simp only [SU2.qmul]; ring
    · convert (((hH0 0).mul (hg_d 2)).sub ((hH0 1).mul (hg_d 3))).add
        ((hH0 2).mul (hg_d 0)) |>.add ((hH0 3).mul (hg_d 1)) using 1
      simp only [SU2.qmul]; ring
    · convert (((hH0 0).mul (hg_d 3)).add ((hH0 1).mul (hg_d 2))).sub
        ((hH0 2).mul (hg_d 1)) |>.add ((hH0 3).mul (hg_d 0)) using 1
      simp only [SU2.qmul]; ring
  have horth : (g.val (p s)).1 0 * gaugeMapDeriv g i (p s) 0 +
      (g.val (p s)).1 1 * gaugeMapDeriv g i (p s) 1 +
      (g.val (p s)).1 2 * gaugeMapDeriv g i (p s) 2 +
      (g.val (p s)).1 3 * gaugeMapDeriv g i (p s) 3 = 0 := by
    have hconst : (fun t => (g.val (p t)).1 0 ^ 2 + (g.val (p t)).1 1 ^ 2 +
        (g.val (p t)).1 2 ^ 2 + (g.val (p t)).1 3 ^ 2) = fun _ => (1 : ℝ) :=
      funext fun t => (g.val (p t)).2
    have hd1 : HasDerivAt (fun t => (g.val (p t)).1 0 ^ 2 + (g.val (p t)).1 1 ^ 2 +
        (g.val (p t)).1 2 ^ 2 + (g.val (p t)).1 3 ^ 2) 0 s := by
      rw [hconst]; exact hasDerivAt_const s (1 : ℝ)
    have hd2 := (((((hg_d 0).pow 2).add ((hg_d 1).pow 2)).add ((hg_d 2).pow 2)).add ((hg_d 3).pow 2))
    have heq := hd1.unique hd2
    norm_num at heq
    linarith

  set qA : Fin 4 → ℝ := fun j => (1 / 2 : ℝ) * imagQ (noncommProfile (p s) i) j
  set qConj := SU2.qmul (SU2.qconj (g.val (p s)).1) (SU2.qmul qA (g.val (p s)).1)
  set qMaurer := SU2.qmul (SU2.qconj (g.val (p s)).1) (gaugeMapDeriv g i (p s))
  have hzero0 : qConj 0 + qMaurer 0 = 0 := by
    have hqC0 : qConj 0 = 0 := by
      dsimp only [qConj, qA, SU2.qmul, SU2.qconj, imagQ]; ring
    have hqM0 : qMaurer 0 = 0 := by
      dsimp only [qMaurer, SU2.qmul, SU2.qconj]; linarith
    linarith
  have himag_eq : (fun j => (1 / 2 : ℝ) * imagQ (gaugeTransform3 g noncommProfile (p s) i) j) =
      fun j => qConj j + qMaurer j := by
    funext j
    fin_cases j
    · simp only [imagQ, mul_zero]; exact hzero0.symm
    · simp [gaugeTransform3, imagQ, projIm, qConj, qMaurer, qA]
    · simp [gaugeTransform3, imagQ, projIm, qConj, qMaurer, qA]
    · simp [gaugeTransform3, imagQ, projIm, qConj, qMaurer, qA]
  refine hraw.congr_deriv ?_
  have hq1 : SU2.qmul (SU2.qmul (H0 s) (g.val (p s)).1) qConj =
      SU2.qmul (H0 s) (SU2.qmul qA (g.val (p s)).1) := by
    dsimp only [qConj]; rw [qmul_assoc_raw, qmul_qconj_cancel_raw]
  have hq2 : SU2.qmul (SU2.qmul (H0 s) (g.val (p s)).1) qMaurer =
      SU2.qmul (H0 s) (gaugeMapDeriv g i (p s)) := by
    dsimp only [qMaurer]; rw [qmul_assoc_raw, qmul_qconj_cancel_raw]
  rw [himag_eq, qmul_add_right_raw]
  dsimp only
  rw [hq1, hq2, qmul_assoc_raw]

lemma noncommProfile_rectangle_holonomy_bound (g : GaugeMap3)
    {x0 y0 z0 : ℝ} (hx0 : x0 ∈ Icc (0 : ℝ) (1 / 4))
    (hy0 : y0 ∈ Icc (0 : ℝ) (1 / 2)) (hz0 : z0 ∈ Icc (0 : ℝ) (1 / 2)) :
    Real.sqrt 2 ≤
      (1 / 2 : ℝ) * (∫ x in x0..(x0 + 2),
          Real.sqrt (∑ a : Fin 3, (gaugeTransform3 g noncommProfile ![x, y0, z0] 0 a) ^ 2)) +
      (1 / 2 : ℝ) * (∫ y in y0..(y0 + 2),
          Real.sqrt (∑ a : Fin 3, (gaugeTransform3 g noncommProfile ![x0 + 2, y, z0] 1 a) ^ 2)) +
      (1 / 2 : ℝ) * (∫ x in x0..(x0 + 2),
          Real.sqrt (∑ a : Fin 3, (gaugeTransform3 g noncommProfile ![x, y0 + 2, z0] 0 a) ^ 2)) +
      (1 / 2 : ℝ) * (∫ y in y0..(y0 + 2),
          Real.sqrt (∑ a : Fin 3, (gaugeTransform3 g noncommProfile ![x0, y, z0] 1 a) ^ 2)) := by
  have hqnorm_half : ∀ v : Vec 3,
      qnorm (fun k => (1 / 2 : ℝ) * imagQ v k) =
        (1 / 2 : ℝ) * Real.sqrt (∑ a : Fin 3, (v a) ^ 2) := by
    intro v
    unfold qnorm imagQ
    simp only [Fin.sum_univ_three, mul_zero, zero_pow (by decide : 2 ≠ 0), zero_add, mul_pow]
    rw [← mul_add, ← mul_add, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]

  have he1_y0 : bumpEta1 y0 = 1 := bumpEta1.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; dsimp only [bumpEta1]
    constructor <;> linarith [hy0.1, hy0.2])
  have hez_z0 : bumpEtaZ z0 = 1 := bumpEtaZ.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; dsimp only [bumpEtaZ]
    constructor <;> linarith [hz0.1, hz0.2])
  have he2_right : bumpEta2 (x0 + 2) = 1 := bumpEta2.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; dsimp only [bumpEta2]
    constructor <;> linarith [hx0.1, hx0.2])
  have he1_top : bumpEta1 (y0 + 2) = 0 := bumpEta1.zero_of_le_dist (by
    rw [Real.dist_eq, abs_of_pos (by linarith [hy0.1])]; dsimp only [bumpEta1]; linarith [hy0.1])
  have he2_left : bumpEta2 x0 = 0 := bumpEta2.zero_of_le_dist (by
    rw [Real.dist_eq, abs_of_neg (by linarith [hx0.2])]; dsimp only [bumpEta2]; linarith [hx0.2])
  have hphi1_zero_lo : ∀ x ≤ (1 / 2 : ℝ), bumpPhi1 x = 0 := fun x hx =>
    bumpPhi1.zero_of_le_dist (by
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]; dsimp only [bumpPhi1]; linarith)
  have hphi1_zero_hi : ∀ x ≥ (3 / 4 : ℝ), bumpPhi1 x = 0 := fun x hx =>
    bumpPhi1.zero_of_le_dist (by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]; dsimp only [bumpPhi1]; linarith)
  have hphi2_zero_lo : ∀ y ≤ (3 / 4 : ℝ), bumpPhi2 y = 0 := fun y hy =>
    bumpPhi2.zero_of_le_dist (by
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]; dsimp only [bumpPhi2]; linarith)
  have hphi2_zero_hi : ∀ y ≥ (1 : ℝ), bumpPhi2 y = 0 := fun y hy =>
    bumpPhi2.zero_of_le_dist (by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]; dsimp only [bumpPhi2]; linarith)
  have hInt1 : ∫ x in x0..(x0 + 2), normPhi1 x = Real.pi := by
    unfold normPhi1
    rw [intervalIntegral.integral_const_mul]
    have hEq : ∫ x in x0..(x0 + 2), bumpPhi1 x = ∫ x in (0 : ℝ)..2, bumpPhi1 x := by
      have hc := bumpPhi1.continuous
      have hA := intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable (μ := volume) 0 x0) (hc.intervalIntegrable (μ := volume) x0 2)
      have hB := intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable (μ := volume) x0 2) (hc.intervalIntegrable (μ := volume) 2 (x0 + 2))
      have hZ1 : ∫ x in (0 : ℝ)..x0, bumpPhi1 x = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun x hx => by
          rw [uIcc_of_le hx0.1] at hx; exact hphi1_zero_lo x (by linarith [hx.2, hx0.2])]
        simp
      have hZ2 : ∫ x in (2 : ℝ)..(x0 + 2), bumpPhi1 x = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun x hx => by
          rw [uIcc_of_le (by linarith [hx0.1])] at hx; exact hphi1_zero_hi x (by linarith [hx.1])]
        simp
      linarith
    rw [hEq]
    exact div_mul_cancel₀ Real.pi bumpPhi1_int_pos.ne'
  have hInt2 : ∫ y in y0..(y0 + 2), normPhi2 y = Real.pi := by
    unfold normPhi2
    rw [intervalIntegral.integral_const_mul]
    have hEq : ∫ y in y0..(y0 + 2), bumpPhi2 y = ∫ y in (0 : ℝ)..2, bumpPhi2 y := by
      have hc := bumpPhi2.continuous
      have hA := intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable (μ := volume) 0 y0) (hc.intervalIntegrable (μ := volume) y0 2)
      have hB := intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable (μ := volume) y0 2) (hc.intervalIntegrable (μ := volume) 2 (y0 + 2))
      have hZ1 : ∫ y in (0 : ℝ)..y0, bumpPhi2 y = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun y hy => by
          rw [uIcc_of_le hy0.1] at hy; exact hphi2_zero_lo y (by linarith [hy.2, hy0.2])]
        simp
      have hZ2 : ∫ y in (2 : ℝ)..(y0 + 2), bumpPhi2 y = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun y hy => by
          rw [uIcc_of_le (by linarith [hy0.1])] at hy; exact hphi2_zero_hi y (by linarith [hy.1])]
        simp
      linarith
    rw [hEq]
    exact div_mul_cancel₀ Real.pi bumpPhi2_int_pos.ne'

  let pBot : ℝ → Vec 3 := fun x => ![x, y0, z0]
  let pRight : ℝ → Vec 3 := fun y => ![x0 + 2, y, z0]
  let pTop : ℝ → Vec 3 := fun x => ![x, y0 + 2, z0]
  let pLeft : ℝ → Vec 3 := fun y => ![x0, y, z0]
  have hpBot_d : ∀ s, HasDerivAt pBot (eVec 0) s := fun s => by
    have hlin : pBot = fun t => ![0, y0, z0] + t • eVec 0 := by
      funext t j; fin_cases j <;> simp [pBot, eVec]
    rw [hlin]
    simpa using ((hasDerivAt_id s).smul_const (eVec (n := 3) 0)).const_add (![0, y0, z0] : Vec 3)
  have hpRight_d : ∀ s, HasDerivAt pRight (eVec 1) s := fun s => by
    have hlin : pRight = fun t => ![x0 + 2, 0, z0] + t • eVec 1 := by
      funext t j; fin_cases j <;> simp [pRight, eVec]
    rw [hlin]
    simpa using ((hasDerivAt_id s).smul_const (eVec (n := 3) 1)).const_add (![x0 + 2, 0, z0] : Vec 3)
  have hpTop_d : ∀ s, HasDerivAt pTop (eVec 0) s := fun s => by
    have hlin : pTop = fun t => ![0, y0 + 2, z0] + t • eVec 0 := by
      funext t j; fin_cases j <;> simp [pTop, eVec]
    rw [hlin]
    simpa using ((hasDerivAt_id s).smul_const (eVec (n := 3) 0)).const_add (![0, y0 + 2, z0] : Vec 3)
  have hpLeft_d : ∀ s, HasDerivAt pLeft (eVec 1) s := fun s => by
    have hlin : pLeft = fun t => ![x0, 0, z0] + t • eVec 1 := by
      funext t j; fin_cases j <;> simp [pLeft, eVec]
    rw [hlin]
    simpa using ((hasDerivAt_id s).smul_const (eVec (n := 3) 1)).const_add (![x0, 0, z0] : Vec 3)

  have hcont_qmul : ∀ (H : ℝ → Fin 4 → ℝ) (p : ℝ → Vec 3) (i : Fin 3),
      (∀ k, Continuous (fun s => H s k)) → Continuous p →
      Continuous (fun s => SU2.qmul (H s)
        (fun j => (1 / 2 : ℝ) * imagQ (gaugeTransform3 g noncommProfile (p s) i) j)) := by
    intro H p i hH hp
    refine continuous_pi fun k => ?_
    have hB : ∀ j, Continuous (fun s => (1 / 2 : ℝ) * imagQ (gaugeTransform3 g noncommProfile (p s) i) j) := by
      intro j
      fin_cases j
      · simp [imagQ, continuous_const]
      · exact continuous_const.mul ((continuous_gaugeTransform3_noncomm g i 0).comp hp)
      · exact continuous_const.mul ((continuous_gaugeTransform3_noncomm g i 1).comp hp)
      · exact continuous_const.mul ((continuous_gaugeTransform3_noncomm g i 2).comp hp)
    fin_cases k <;> simp only [SU2.qmul] <;> fun_prop

  let θ1 : ℝ → ℝ := fun x => (1 / 2 : ℝ) * ∫ t in x0..x, normPhi1 t
  let H1 : ℝ → Fin 4 → ℝ := fun x => ![Real.cos (θ1 x), Real.sin (θ1 x), 0, 0]
  have hθ1_d : ∀ s, HasDerivAt θ1 ((1 / 2 : ℝ) * normPhi1 s) s := fun s => by
    have hc : Continuous normPhi1 := continuous_const.mul bumpPhi1.continuous
    exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (μ := volume) x0 s)
      (hc.stronglyMeasurableAtFilter volume (𝓝 s)) hc.continuousAt).const_mul (1 / 2 : ℝ)
  have hH1_unit : ∀ s, qnorm (H1 s) = 1 := fun s => by
    unfold qnorm H1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]
  have hH1_ode : ∀ s k, HasDerivAt (fun t => H1 t k)
      (SU2.qmul (H1 s) (fun j => (1 / 2 : ℝ) * imagQ (noncommProfile (pBot s) 0) j) k) s := by
    intro s k
    have hval : noncommProfile (pBot s) 0 = ![normPhi1 s, 0, 0] := by
      funext a; fin_cases a <;> simp [noncommProfile, pBot, he1_y0, hez_z0]
    rw [hval]
    fin_cases k
    · change HasDerivAt (fun t => Real.cos (θ1 t)) _ s
      convert (hθ1_d s).cos using 1
      simp only [H1, SU2.qmul, imagQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    · change HasDerivAt (fun t => Real.sin (θ1 t)) _ s
      convert (hθ1_d s).sin using 1
      simp only [H1, SU2.qmul, imagQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    · change HasDerivAt (fun _ => (0 : ℝ)) _ s
      convert hasDerivAt_const s (0 : ℝ) using 1
      simp only [H1, SU2.qmul, imagQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    · change HasDerivAt (fun _ => (0 : ℝ)) _ s
      convert hasDerivAt_const s (0 : ℝ) using 1
      simp only [H1, SU2.qmul, imagQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
  have hSeg1 :
      qnorm (fun k => SU2.qmul (H1 (x0 + 2)) (g.val (pBot (x0 + 2))).1 k -
          SU2.qmul (H1 x0) (g.val (pBot x0)).1 k) ≤
      (1 / 2 : ℝ) * ∫ x in x0..(x0 + 2),
        Real.sqrt (∑ a : Fin 3, (gaugeTransform3 g noncommProfile ![x, y0, z0] 0 a) ^ 2) := by
    have h := holonomy_segment_bound (a := x0) (b := x0 + 2) (by linarith)
      (H := fun s => SU2.qmul (H1 s) (g.val (pBot s)).1)
      (B := fun s j => (1 / 2 : ℝ) * imagQ (gaugeTransform3 g noncommProfile (pBot s) 0) j)
      (fun s _ => by rw [qnorm_qmul, hH1_unit s, qnorm_unit, one_mul])
      (fun s _ k => gauge_transport_ode g H1 pBot 0 s (hH1_ode s) (hpBot_d s) k)
      ((hcont_qmul (fun s => SU2.qmul (H1 s) (g.val (pBot s)).1) pBot 0
        (fun k => by
          have hc1 : Continuous θ1 :=
            continuous_iff_continuousAt.mpr fun s => (hθ1_d s).continuousAt
          have hcH : ∀ j, Continuous (fun s => H1 s j) := fun j => by fin_cases j <;> simp [H1] <;> fun_prop
          have hcp : Continuous pBot := continuous_pi fun j => by fin_cases j <;> simp [pBot] <;> fun_prop
          have hcg : ∀ j, Continuous (fun s => (g.val (pBot s)).1 j) := fun j => (g.smooth j).continuous.comp hcp
          fin_cases k <;> simp only [SU2.qmul] <;> fun_prop)
        (continuous_pi fun j => by fin_cases j <;> simp [pBot] <;> fun_prop)).continuousOn)
    rw [← intervalIntegral.integral_const_mul]
    refine h.trans (le_of_eq (intervalIntegral.integral_congr fun x _ => hqnorm_half _))

  let θ2 : ℝ → ℝ := fun y => (1 / 2 : ℝ) * ∫ t in y0..y, normPhi2 t
  let H2 : ℝ → Fin 4 → ℝ := fun y => ![0, Real.cos (θ2 y), 0, Real.sin (θ2 y)]
  have hθ2_d : ∀ s, HasDerivAt θ2 ((1 / 2 : ℝ) * normPhi2 s) s := fun s => by
    have hc : Continuous normPhi2 := continuous_const.mul bumpPhi2.continuous
    exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (μ := volume) y0 s)
      (hc.stronglyMeasurableAtFilter volume (𝓝 s)) hc.continuousAt).const_mul (1 / 2 : ℝ)
  have hH2_unit : ∀ s, qnorm (H2 s) = 1 := fun s => by
    unfold qnorm H2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, add_zero]
    rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]
  have hH2_ode : ∀ s k, HasDerivAt (fun t => H2 t k)
      (SU2.qmul (H2 s) (fun j => (1 / 2 : ℝ) * imagQ (noncommProfile (pRight s) 1) j) k) s := by
    intro s k
    have hval : noncommProfile (pRight s) 1 = ![0, normPhi2 s, 0] := by
      funext a; fin_cases a <;> simp [noncommProfile, pRight, he2_right, hez_z0]
    rw [hval]
    fin_cases k
    · change HasDerivAt (fun _ => (0 : ℝ)) _ s
      convert hasDerivAt_const s (0 : ℝ) using 1
      simp only [H2, SU2.qmul, imagQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    · change HasDerivAt (fun t => Real.cos (θ2 t)) _ s
      convert (hθ2_d s).cos using 1
      simp only [H2, SU2.qmul, imagQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    · change HasDerivAt (fun _ => (0 : ℝ)) _ s
      convert hasDerivAt_const s (0 : ℝ) using 1
      simp only [H2, SU2.qmul, imagQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    · change HasDerivAt (fun t => Real.sin (θ2 t)) _ s
      convert (hθ2_d s).sin using 1
      simp only [H2, SU2.qmul, imagQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
  have hSeg2 :
      qnorm (fun k => SU2.qmul (H2 (y0 + 2)) (g.val (pRight (y0 + 2))).1 k -
          SU2.qmul (H2 y0) (g.val (pRight y0)).1 k) ≤
      (1 / 2 : ℝ) * ∫ y in y0..(y0 + 2),
        Real.sqrt (∑ a : Fin 3, (gaugeTransform3 g noncommProfile ![x0 + 2, y, z0] 1 a) ^ 2) := by
    have h := holonomy_segment_bound (a := y0) (b := y0 + 2) (by linarith)
      (H := fun s => SU2.qmul (H2 s) (g.val (pRight s)).1)
      (B := fun s j => (1 / 2 : ℝ) * imagQ (gaugeTransform3 g noncommProfile (pRight s) 1) j)
      (fun s _ => by rw [qnorm_qmul, hH2_unit s, qnorm_unit, one_mul])
      (fun s _ k => gauge_transport_ode g H2 pRight 1 s (hH2_ode s) (hpRight_d s) k)
      ((hcont_qmul (fun s => SU2.qmul (H2 s) (g.val (pRight s)).1) pRight 1
        (fun k => by
          have hc2 : Continuous θ2 :=
            continuous_iff_continuousAt.mpr fun s => (hθ2_d s).continuousAt
          have hcH : ∀ j, Continuous (fun s => H2 s j) := fun j => by fin_cases j <;> simp [H2] <;> fun_prop
          have hcp : Continuous pRight := continuous_pi fun j => by fin_cases j <;> simp [pRight] <;> fun_prop
          have hcg : ∀ j, Continuous (fun s => (g.val (pRight s)).1 j) := fun j => (g.smooth j).continuous.comp hcp
          fin_cases k <;> simp only [SU2.qmul] <;> fun_prop)
        (continuous_pi fun j => by fin_cases j <;> simp [pRight] <;> fun_prop)).continuousOn)
    rw [← intervalIntegral.integral_const_mul]
    refine h.trans (le_of_eq (intervalIntegral.integral_congr fun y _ => hqnorm_half _))

  let H3 : ℝ → Fin 4 → ℝ := fun _ => su2Q_K.1
  have hH3_ode : ∀ s k, HasDerivAt (fun t => H3 t k)
      (SU2.qmul (H3 s) (fun j => (1 / 2 : ℝ) * imagQ (noncommProfile (pTop s) 0) j) k) s := by
    intro s k
    have hval : noncommProfile (pTop s) 0 = 0 := by
      funext a; fin_cases a <;> simp [noncommProfile, pTop, he1_top]
    rw [hval]
    convert hasDerivAt_const s (su2Q_K.1 k) using 1
    fin_cases k <;> simp [SU2.qmul, imagQ]
  have hSeg3 :
      qnorm (fun k => SU2.qmul su2Q_K.1 (g.val (pTop (x0 + 2))).1 k -
          SU2.qmul su2Q_K.1 (g.val (pTop x0)).1 k) ≤
      (1 / 2 : ℝ) * ∫ x in x0..(x0 + 2),
        Real.sqrt (∑ a : Fin 3, (gaugeTransform3 g noncommProfile ![x, y0 + 2, z0] 0 a) ^ 2) := by
    have h := holonomy_segment_bound (a := x0) (b := x0 + 2) (by linarith)
      (H := fun s => SU2.qmul (H3 s) (g.val (pTop s)).1)
      (B := fun s j => (1 / 2 : ℝ) * imagQ (gaugeTransform3 g noncommProfile (pTop s) 0) j)
      (fun s _ => by rw [qnorm_qmul, qnorm_unit, qnorm_unit, one_mul])
      (fun s _ k => gauge_transport_ode g H3 pTop 0 s (hH3_ode s) (hpTop_d s) k)
      ((hcont_qmul (fun s => SU2.qmul (H3 s) (g.val (pTop s)).1) pTop 0
        (fun k => by
          have hcp : Continuous pTop := continuous_pi fun j => by fin_cases j <;> simp [pTop] <;> fun_prop
          have hcg : ∀ j, Continuous (fun s => (g.val (pTop s)).1 j) := fun j => (g.smooth j).continuous.comp hcp
          fin_cases k <;> simp only [H3, SU2.qmul] <;> fun_prop)
        (continuous_pi fun j => by fin_cases j <;> simp [pTop] <;> fun_prop)).continuousOn)
    rw [← intervalIntegral.integral_const_mul]
    refine h.trans (le_of_eq (intervalIntegral.integral_congr fun x _ => hqnorm_half _))

  let H4 : ℝ → Fin 4 → ℝ := fun _ => su2Q_K.1
  have hH4_ode : ∀ s k, HasDerivAt (fun t => H4 t k)
      (SU2.qmul (H4 s) (fun j => (1 / 2 : ℝ) * imagQ (noncommProfile (pLeft s) 1) j) k) s := by
    intro s k
    have hval : noncommProfile (pLeft s) 1 = 0 := by
      funext a; fin_cases a <;> simp [noncommProfile, pLeft, he2_left]
    rw [hval]
    convert hasDerivAt_const s (su2Q_K.1 k) using 1
    fin_cases k <;> simp [SU2.qmul, imagQ]
  have hSeg4 :
      qnorm (fun k => SU2.qmul su2Q_K.1 (g.val (pLeft (y0 + 2))).1 k -
          SU2.qmul su2Q_K.1 (g.val (pLeft y0)).1 k) ≤
      (1 / 2 : ℝ) * ∫ y in y0..(y0 + 2),
        Real.sqrt (∑ a : Fin 3, (gaugeTransform3 g noncommProfile ![x0, y, z0] 1 a) ^ 2) := by
    have h := holonomy_segment_bound (a := y0) (b := y0 + 2) (by linarith)
      (H := fun s => SU2.qmul (H4 s) (g.val (pLeft s)).1)
      (B := fun s j => (1 / 2 : ℝ) * imagQ (gaugeTransform3 g noncommProfile (pLeft s) 1) j)
      (fun s _ => by rw [qnorm_qmul, qnorm_unit, qnorm_unit, one_mul])
      (fun s _ k => gauge_transport_ode g H4 pLeft 1 s (hH4_ode s) (hpLeft_d s) k)
      ((hcont_qmul (fun s => SU2.qmul (H4 s) (g.val (pLeft s)).1) pLeft 1
        (fun k => by
          have hcp : Continuous pLeft := continuous_pi fun j => by fin_cases j <;> simp [pLeft] <;> fun_prop
          have hcg : ∀ j, Continuous (fun s => (g.val (pLeft s)).1 j) := fun j => (g.smooth j).continuous.comp hcp
          fin_cases k <;> simp only [H4, SU2.qmul] <;> fun_prop)
        (continuous_pi fun j => by fin_cases j <;> simp [pLeft] <;> fun_prop)).continuousOn)
    rw [← intervalIntegral.integral_const_mul]
    refine h.trans (le_of_eq (intervalIntegral.integral_congr fun y _ => hqnorm_half _))

  have hH1_0 : H1 x0 = SU2.qone := by funext k; fin_cases k <;> simp [H1, θ1, SU2.qone]
  have hH1_2 : H1 (x0 + 2) = su2Q_I.1 := by
    have hth : θ1 (x0 + 2) = Real.pi / 2 := by dsimp only [θ1]; rw [hInt1]; ring
    funext k; fin_cases k <;> simp [H1, hth, su2Q_I, Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hH2_0 : H2 y0 = su2Q_I.1 := by funext k; fin_cases k <;> simp [H2, θ2, su2Q_I]
  have hH2_2 : H2 (y0 + 2) = su2Q_K.1 := by
    have hth : θ2 (y0 + 2) = Real.pi / 2 := by dsimp only [θ2]; rw [hInt2]; ring
    funext k; fin_cases k <;> simp [H2, hth, su2Q_K, Real.cos_pi_div_two, Real.sin_pi_div_two]
  set q00 := SU2.qmul SU2.qone (g.val ![x0, y0, z0]).1
  set q10 := SU2.qmul su2Q_I.1 (g.val ![x0 + 2, y0, z0]).1
  set q11 := SU2.qmul su2Q_K.1 (g.val ![x0 + 2, y0 + 2, z0]).1
  set q01 := SU2.qmul su2Q_K.1 (g.val ![x0, y0 + 2, z0]).1
  set q00' := SU2.qmul su2Q_K.1 (g.val ![x0, y0, z0]).1
  have hqnorm_symm : ∀ p q : Fin 4 → ℝ, qnorm (fun k => p k - q k) = qnorm (fun k => q k - p k) := by
    intro p q; unfold qnorm; congr 1; ring
  have hdist : qnorm (fun k => q00' k - q00 k) = Real.sqrt 2 := by
    have hfac : (fun k => q00' k - q00 k) =
        SU2.qmul (fun j => su2Q_K.1 j - SU2.qone j) (g.val ![x0, y0, z0]).1 := by
      funext k; fin_cases k <;> simp [q00', q00, SU2.qmul, su2Q_K, SU2.qone] <;> ring
    rw [hfac, qnorm_qmul, qnorm_unit, mul_one]
    unfold qnorm su2Q_K SU2.qone
    norm_num
  have htri1 := qnorm_sub_triangle q00' q01 q00
  have htri2 := qnorm_sub_triangle q01 q11 q00
  have htri3 := qnorm_sub_triangle q11 q10 q00
  rw [hdist] at htri1
  rw [hqnorm_symm q00' q01] at htri1
  rw [hqnorm_symm q01 q11] at htri2
  rw [hH1_2, hH1_0] at hSeg1
  rw [hH2_2, hH2_0] at hSeg2
  linarith

lemma box_sqrt_integral_le {a1 b1 a2 b2 a3 b3 : ℝ}
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3)
    {f : Vec 3 → ℝ} (hf_nonneg : ∀ p, 0 ≤ f p) (hf_int : Integrable f) (hf_cont : Continuous f) :
    (∫ z in a3..b3, ∫ y in a2..b2, ∫ x in a1..b1, Real.sqrt (2 * f ![x, y, z])) ≤
      Real.sqrt (2 * ((b1 - a1) * (b2 - a2) * (b3 - a3))) * Real.sqrt (∫ p : Vec 3, f p) := by
  let S : Set (Vec 3) := Set.univ.pi (fun i : Fin 3 =>
    match i with | 0 => Ioc a1 b1 | 1 => Ioc a2 b2 | 2 => Ioc a3 b3)
  have hmeas_S : MeasurableSet S :=
    MeasurableSet.univ_pi fun i => by fin_cases i <;> exact measurableSet_Ioc
  have hvol_raw : volume S =
      ENNReal.ofReal (b1 - a1) * ENNReal.ofReal (b2 - a2) * ENNReal.ofReal (b3 - a3) := by
    change Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)) S = _
    dsimp only [S]
    rw [Measure.pi_pi]
    simp [Fin.prod_univ_three, Real.volume_Ioc, mul_assoc]
  have hvol_lt_top : volume S < ⊤ := by
    rw [hvol_raw]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
      ENNReal.ofReal_lt_top
  have hvol_S : volume.real S = (b1 - a1) * (b2 - a2) * (b3 - a3) := by
    rw [Measure.real, hvol_raw, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sub_nonneg.mpr h1),
      ENNReal.toReal_ofReal (sub_nonneg.mpr h2),
      ENNReal.toReal_ofReal (sub_nonneg.mpr h3)]

  let e3 : Vec 3 ≃ᵐ ℝ × (ℝ × ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).trans
      ((MeasurableEquiv.refl ℝ).prodCongr
        ((MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)).trans
          (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ))))
  have he3_apply : ∀ p : Vec 3, e3 p = (p 2, (p 1, p 0)) := by
    intro p; rfl
  have hmp : MeasurePreserving e3 (volume : Measure (Vec 3)) (volume : Measure (ℝ × (ℝ × ℝ))) :=
    ((MeasurePreserving.id (volume : Measure ℝ)).prod
      ((Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).comp
        (volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)))).comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2)
  have hS_pre : e3 ⁻¹' (Ioc a3 b3 ×ˢ (Ioc a2 b2 ×ˢ Ioc a1 b1)) = S := by
    ext p
    simp only [S, mem_preimage, he3_apply, mem_prod, mem_univ_pi]
    constructor
    · rintro ⟨hz, hy, hx⟩ i
      fin_cases i
      · exact hx
      · exact hy
      · exact hz
    · intro hp
      exact ⟨hp 2, hp 1, hp 0⟩
  have hint_eq :
      (∫ z in a3..b3, ∫ y in a2..b2, ∫ x in a1..b1, Real.sqrt (2 * f ![x, y, z])) =
      ∫ p in S, Real.sqrt (2 * f p) := by
    have hstep1 :
        ∫ p in S, Real.sqrt (2 * f p) =
        ∫ q in (Ioc a3 b3 ×ˢ (Ioc a2 b2 ×ˢ Ioc a1 b1)), Real.sqrt (2 * f ![q.2.2, q.2.1, q.1]) := by
      rw [← hS_pre]
      have h := hmp.setIntegral_preimage_emb e3.measurableEmbedding
        (fun q : ℝ × (ℝ × ℝ) => Real.sqrt (2 * f ![q.2.2, q.2.1, q.1]))
        (Ioc a3 b3 ×ˢ (Ioc a2 b2 ×ˢ Ioc a1 b1))
      rw [← h]
      refine setIntegral_congr_fun (hS_pre ▸ hmeas_S) fun p _ => ?_
      have hp : ![p 0, p 1, p 2] = p := by funext i; fin_cases i <;> rfl
      simp only [he3_apply, hp]
    rw [hstep1]
    have hcont_q : Continuous (fun q : ℝ × (ℝ × ℝ) => Real.sqrt (2 * f ![q.2.2, q.2.1, q.1])) := by
      have hmap : Continuous (fun q : ℝ × (ℝ × ℝ) => (![q.2.2, q.2.1, q.1] : Vec 3)) :=
        continuous_pi fun i => by fin_cases i <;> fun_prop
      exact (continuous_const.mul (hf_cont.comp hmap)).sqrt
    have hint_q : IntegrableOn (fun q : ℝ × (ℝ × ℝ) => Real.sqrt (2 * f ![q.2.2, q.2.1, q.1]))
        (Ioc a3 b3 ×ˢ (Ioc a2 b2 ×ˢ Ioc a1 b1)) :=
      (hcont_q.continuousOn.integrableOn_compact
        (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set
        (prod_mono Ioc_subset_Icc_self (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))
    change (∫ z in a3..b3, ∫ y in a2..b2, ∫ x in a1..b1, Real.sqrt (2 * f ![x, y, z])) =
      ∫ q in (Ioc a3 b3 ×ˢ (Ioc a2 b2 ×ˢ Ioc a1 b1)),
        Real.sqrt (2 * f ![q.2.2, q.2.1, q.1]) ∂(volume.prod volume)
    rw [setIntegral_prod _ hint_q]
    rw [← intervalIntegral.integral_of_le h3]
    refine intervalIntegral.integral_congr fun z _ => ?_
    have hint_yz : IntegrableOn (fun r : ℝ × ℝ => Real.sqrt (2 * f ![r.2, r.1, z]))
        (Ioc a2 b2 ×ˢ Ioc a1 b1) := by
      have hc : Continuous (fun r : ℝ × ℝ => Real.sqrt (2 * f ![r.2, r.1, z])) := by
        have hm : Continuous (fun r : ℝ × ℝ => (![r.2, r.1, z] : Vec 3)) :=
          continuous_pi fun i => by fin_cases i <;> fun_prop
        exact (continuous_const.mul (hf_cont.comp hm)).sqrt
      exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    change (∫ y in a2..b2, ∫ x in a1..b1, Real.sqrt (2 * f ![x, y, z])) =
      ∫ r in (Ioc a2 b2 ×ˢ Ioc a1 b1), Real.sqrt (2 * f ![r.2, r.1, z]) ∂(volume.prod volume)
    rw [setIntegral_prod _ hint_yz, ← intervalIntegral.integral_of_le h2]
    refine intervalIntegral.integral_congr fun y _ => ?_
    rw [intervalIntegral.integral_of_le h1]
  rw [hint_eq]

  have hS_int_f : IntegrableOn f S := hf_int.integrableOn
  have hS_int_sq : IntegrableOn (fun p => Real.sqrt (2 * f p)) S := by
    have hcomp : IsCompact (Set.univ.pi (fun i : Fin 3 =>
        (match i with | 0 => Icc a1 b1 | 1 => Icc a2 b2 | 2 => Icc a3 b3 : Set ℝ))) :=
      isCompact_univ_pi fun i => by fin_cases i <;> exact isCompact_Icc
    exact ((continuous_const.mul hf_cont).sqrt.continuousOn.integrableOn_compact hcomp).mono_set
      (Set.pi_mono fun i _ => by fin_cases i <;> exact Ioc_subset_Icc_self)
  set Aint : ℝ := ∫ p in S, Real.sqrt (2 * f p)
  set Bint : ℝ := ∫ p in S, (2 * f p)
  have hcs : Aint ^ 2 ≤ volume.real S * Bint := by
    have h1_int : IntegrableOn (fun _ : Vec 3 => (1 : ℝ)) S :=
      integrableOn_const (hs := hvol_lt_top.ne)
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * volume.real S - 2 * t * Aint + Bint := by
      intro t
      have hnn : 0 ≤ ∫ p in S, (t - Real.sqrt (2 * f p)) ^ 2 :=
        setIntegral_nonneg hmeas_S fun p _ => sq_nonneg _
      have hexp : ∀ p, (t - Real.sqrt (2 * f p)) ^ 2 =
          t ^ 2 * 1 - (2 * t) * Real.sqrt (2 * f p) + 2 * f p := by
        intro p
        rw [sub_sq, Real.sq_sqrt (mul_nonneg (by norm_num) (hf_nonneg p))]
        ring
      simp_rw [hexp] at hnn
      rw [integral_add (f := fun p => t ^ 2 * 1 - (2 * t) * Real.sqrt (2 * f p))
            (g := fun p => 2 * f p)
            ((h1_int.const_mul (t ^ 2)).sub (hS_int_sq.const_mul (2 * t)))
            (hS_int_f.const_mul 2),
          integral_sub (f := fun _ => t ^ 2 * (1 : ℝ))
            (g := fun p => (2 * t) * Real.sqrt (2 * f p))
            (h1_int.const_mul (t ^ 2)) (hS_int_sq.const_mul (2 * t)),
          integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul, mul_one] at hnn
      exact hnn
    by_cases hv : volume.real S = 0
    · rw [hv, zero_mul]
      have h0 : Aint = 0 := by
        have hvol0 : volume S = 0 := by
          rw [Measure.real] at hv
          exact (ENNReal.toReal_eq_zero_iff _).mp hv |>.resolve_right hvol_lt_top.ne
        dsimp only [Aint]
        rw [Measure.restrict_eq_zero.mpr hvol0, integral_zero_measure]
      rw [h0]; norm_num
    · have hvpos : 0 < volume.real S :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hv)
      have hq := hquad (Aint / volume.real S)
      have hsimp : (Aint / volume.real S) ^ 2 * volume.real S -
          2 * (Aint / volume.real S) * Aint + Bint =
          (volume.real S * Bint - Aint ^ 2) / volume.real S := by
        field_simp [hvpos.ne']; ring
      rw [hsimp, le_div_iff₀ hvpos, zero_mul] at hq
      linarith
  have hle_full : Bint ≤ 2 * ∫ p : Vec 3, f p := by
    dsimp only [Bint]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hf_int (Eventually.of_forall hf_nonneg)) (by norm_num)
  have hsq_le : Aint ^ 2 ≤
      (2 * ((b1 - a1) * (b2 - a2) * (b3 - a3))) * ∫ p : Vec 3, f p := by
    rw [hvol_S] at hcs
    have hnn : 0 ≤ (b1 - a1) * (b2 - a2) * (b3 - a3) := by
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)) (sub_nonneg.mpr h3)
    have h1' := hcs.trans (mul_le_mul_of_nonneg_left hle_full hnn)
    linarith
  have hint_nn : 0 ≤ Aint :=
    setIntegral_nonneg hmeas_S fun _ _ => Real.sqrt_nonneg _
  have hfull_nn : 0 ≤ ∫ p : Vec 3, f p := integral_nonneg hf_nonneg
  have hrhs_nn : 0 ≤ Real.sqrt (2 * ((b1 - a1) * (b2 - a2) * (b3 - a3))) *
      Real.sqrt (∫ p : Vec 3, f p) := by positivity
  apply (sq_le_sq₀ hint_nn hrhs_nn).mp
  rw [mul_pow, Real.sq_sqrt (by
      exact mul_nonneg (by norm_num)
        (mul_nonneg (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)) (sub_nonneg.mpr h3))),
    Real.sq_sqrt hfull_nn]
  exact hsq_le

theorem continuum_noncommuting_survives_gauge_reduction :
    (∀ g : GaugeMap3, AdmissibleGauge noncommProfile g →
      (1 / 432 : ℝ) ≤ localMassIntegral3 (gaugeTransform3 g noncommProfile)) ∧
    (1 / 432 : ℝ) ≤ gaugeReducedInf noncommProfile ∧
    ∀ lam > 0, (1 / 432 : ℝ) * lam⁻¹ ≤ gaugeReducedInf (scaleField lam noncommProfile) := by
  have hbound : ∀ g : GaugeMap3, AdmissibleGauge noncommProfile g →
      (1 / 432 : ℝ) ≤ localMassIntegral3 (gaugeTransform3 g noncommProfile) := by
    intro g hadm
    set f : Vec 3 → ℝ := localMassDensity3 (gaugeTransform3 g noncommProfile)
    have hf_nn : ∀ p, 0 ≤ f p := localMassDensity3_nonneg _
    have hf_cont : Continuous f := by
      have hc : ∀ i a, Continuous (fun p : Vec 3 => gaugeTransform3 g noncommProfile p i a) :=
        fun i a => continuous_gaugeTransform3_noncomm g i a
      unfold f localMassDensity3
      simp only [Fin.sum_univ_three]
      fun_prop
    have hcomp_le : ∀ (p : Vec 3) (i : Fin 3),
        Real.sqrt (∑ a : Fin 3, (gaugeTransform3 g noncommProfile p i a) ^ 2) ≤
          Real.sqrt (2 * f p) := by
      intro p i
      apply Real.sqrt_le_sqrt
      have h1 : ∑ a : Fin 3, (gaugeTransform3 g noncommProfile p i a) ^ 2 ≤
          ∑ j : Fin 3, ∑ a : Fin 3, (gaugeTransform3 g noncommProfile p j a) ^ 2 :=
        Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun a _ => sq_nonneg _) (Finset.mem_univ i)
      unfold f localMassDensity3
      linarith

    have hpt_box : ∀ x0 ∈ Icc (0 : ℝ) (1 / 4), ∀ y0 ∈ Icc (0 : ℝ) (1 / 2),
        ∀ z0 ∈ Icc (0 : ℝ) (1 / 2),
        Real.sqrt 2 ≤
          (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..(9 / 4 : ℝ), Real.sqrt (2 * f ![x, y0, z0])) +
          (1 / 2 : ℝ) * (∫ y in (0 : ℝ)..(5 / 2 : ℝ), Real.sqrt (2 * f ![x0 + 2, y, z0])) +
          (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..(9 / 4 : ℝ), Real.sqrt (2 * f ![x, y0 + 2, z0])) +
          (1 / 2 : ℝ) * (∫ y in (0 : ℝ)..(5 / 2 : ℝ), Real.sqrt (2 * f ![x0, y, z0])) := by
      intro x0 hx0 y0 hy0 z0 hz0
      have hrect := noncommProfile_rectangle_holonomy_bound g hx0 hy0 hz0
      have hsub_int : ∀ {u v A B : ℝ} {φ ψ : ℝ → ℝ}, A ≤ u → u ≤ v → v ≤ B →
          Continuous φ → Continuous ψ → (∀ t, 0 ≤ ψ t) → (∀ t, φ t ≤ ψ t) →
          (∫ t in u..v, φ t) ≤ ∫ t in A..B, ψ t := by
        intro u v A B φ ψ hAu huv hvB hφ hψ hnn hle
        have h1 : (∫ t in u..v, φ t) ≤ ∫ t in u..v, ψ t :=
          intervalIntegral.integral_mono_on huv (hφ.intervalIntegrable u v)
            (hψ.intervalIntegrable u v) (fun t _ => hle t)
        have h2 := intervalIntegral.integral_add_adjacent_intervals
          (hψ.intervalIntegrable (μ := volume) A u) (hψ.intervalIntegrable (μ := volume) u v)
        have h3 := intervalIntegral.integral_add_adjacent_intervals
          (hψ.intervalIntegrable (μ := volume) A v) (hψ.intervalIntegrable (μ := volume) v B)
        have hnn1 : 0 ≤ ∫ t in A..u, ψ t := intervalIntegral.integral_nonneg hAu fun t _ => hnn t
        have hnn2 : 0 ≤ ∫ t in v..B, ψ t := intervalIntegral.integral_nonneg hvB fun t _ => hnn t
        linarith
      have hc_sqrt2 : ∀ (p : ℝ → Vec 3), Continuous p → Continuous (fun t => Real.sqrt (2 * f (p t))) :=
        fun p hp => (continuous_const.mul (hf_cont.comp hp)).sqrt
      have hc_comp : ∀ (p : ℝ → Vec 3) (i : Fin 3), Continuous p →
          Continuous (fun t => Real.sqrt (∑ a : Fin 3, (gaugeTransform3 g noncommProfile (p t) i a) ^ 2)) := by
        intro p i hp
        have hca : ∀ a : Fin 3, Continuous (fun t => gaugeTransform3 g noncommProfile (p t) i a) :=
          fun a => (continuous_gaugeTransform3_noncomm g i a).comp hp
        simp only [Fin.sum_univ_three]
        fun_prop
      have hE1 := hsub_int (u := x0) (v := x0 + 2) (A := 0) (B := 9 / 4)
        hx0.1 (by linarith) (by linarith [hx0.2])
        (hc_comp (fun x => ![x, y0, z0]) 0 (continuous_pi fun j => by fin_cases j <;> fun_prop))
        (hc_sqrt2 (fun x => ![x, y0, z0]) (continuous_pi fun j => by fin_cases j <;> fun_prop))
        (fun _ => Real.sqrt_nonneg _) (fun x => hcomp_le ![x, y0, z0] 0)
      have hE2 := hsub_int (u := y0) (v := y0 + 2) (A := 0) (B := 5 / 2)
        hy0.1 (by linarith) (by linarith [hy0.2])
        (hc_comp (fun y => ![x0 + 2, y, z0]) 1 (continuous_pi fun j => by fin_cases j <;> fun_prop))
        (hc_sqrt2 (fun y => ![x0 + 2, y, z0]) (continuous_pi fun j => by fin_cases j <;> fun_prop))
        (fun _ => Real.sqrt_nonneg _) (fun y => hcomp_le ![x0 + 2, y, z0] 1)
      have hE3 := hsub_int (u := x0) (v := x0 + 2) (A := 0) (B := 9 / 4)
        hx0.1 (by linarith) (by linarith [hx0.2])
        (hc_comp (fun x => ![x, y0 + 2, z0]) 0 (continuous_pi fun j => by fin_cases j <;> fun_prop))
        (hc_sqrt2 (fun x => ![x, y0 + 2, z0]) (continuous_pi fun j => by fin_cases j <;> fun_prop))
        (fun _ => Real.sqrt_nonneg _) (fun x => hcomp_le ![x, y0 + 2, z0] 0)
      have hE4 := hsub_int (u := y0) (v := y0 + 2) (A := 0) (B := 5 / 2)
        hy0.1 (by linarith) (by linarith [hy0.2])
        (hc_comp (fun y => ![x0, y, z0]) 1 (continuous_pi fun j => by fin_cases j <;> fun_prop))
        (hc_sqrt2 (fun y => ![x0, y, z0]) (continuous_pi fun j => by fin_cases j <;> fun_prop))
        (fun _ => Real.sqrt_nonneg _) (fun y => hcomp_le ![x0, y, z0] 1)
      linarith

    let I1 (z0 : ℝ) := ∫ y0 in (0 : ℝ)..(1 / 2 : ℝ), ∫ x in (0 : ℝ)..(9 / 4 : ℝ), Real.sqrt (2 * f ![x, y0, z0])
    let I2 (z0 : ℝ) := ∫ x0 in (0 : ℝ)..(1 / 4 : ℝ), ∫ y in (0 : ℝ)..(5 / 2 : ℝ), Real.sqrt (2 * f ![x0 + 2, y, z0])
    let I3 (z0 : ℝ) := ∫ y0 in (0 : ℝ)..(1 / 2 : ℝ), ∫ x in (0 : ℝ)..(9 / 4 : ℝ), Real.sqrt (2 * f ![x, y0 + 2, z0])
    let I4 (z0 : ℝ) := ∫ x0 in (0 : ℝ)..(1 / 4 : ℝ), ∫ y in (0 : ℝ)..(5 / 2 : ℝ), Real.sqrt (2 * f ![x0, y, z0])
    have hc_param : ∀ {a b : ℝ} (gfun : ℝ → ℝ → ℝ),
        Continuous (Function.uncurry gfun) → Continuous (fun s => ∫ t in a..b, gfun s t) := by
      intro a b gfun hcg
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcg a b

    have hstep_x0 : ∀ y0 ∈ Icc (0 : ℝ) (1 / 2), ∀ z0 ∈ Icc (0 : ℝ) (1 / 2),
        (1 / 4 : ℝ) * Real.sqrt 2 ≤
          (1 / 8 : ℝ) * (∫ x in (0 : ℝ)..(9 / 4 : ℝ), Real.sqrt (2 * f ![x, y0, z0])) +
          (1 / 2 : ℝ) * I2 z0 +
          (1 / 8 : ℝ) * (∫ x in (0 : ℝ)..(9 / 4 : ℝ), Real.sqrt (2 * f ![x, y0 + 2, z0])) +
          (1 / 2 : ℝ) * I4 z0 := by
      intro y0 hy0 z0 hz0
      have hc2 : Continuous (fun x0 : ℝ => ∫ y in (0 : ℝ)..(5 / 2 : ℝ), Real.sqrt (2 * f ![x0 + 2, y, z0])) :=
        hc_param (fun x0 y => Real.sqrt (2 * f ![x0 + 2, y, z0]))
          ((continuous_const.mul (hf_cont.comp (continuous_pi fun j => by fin_cases j <;> fun_prop))).sqrt)
      have hc4 : Continuous (fun x0 : ℝ => ∫ y in (0 : ℝ)..(5 / 2 : ℝ), Real.sqrt (2 * f ![x0, y, z0])) :=
        hc_param (fun x0 y => Real.sqrt (2 * f ![x0, y, z0]))
          ((continuous_const.mul (hf_cont.comp (continuous_pi fun j => by fin_cases j <;> fun_prop))).sqrt)
      have hint_rhs : IntervalIntegrable (fun x0 : ℝ =>
          (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..(9 / 4 : ℝ), Real.sqrt (2 * f ![x, y0, z0])) +
          (1 / 2 : ℝ) * (∫ y in (0 : ℝ)..(5 / 2 : ℝ), Real.sqrt (2 * f ![x0 + 2, y, z0])) +
          (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..(9 / 4 : ℝ), Real.sqrt (2 * f ![x, y0 + 2, z0])) +
          (1 / 2 : ℝ) * (∫ y in (0 : ℝ)..(5 / 2 : ℝ), Real.sqrt (2 * f ![x0, y, z0])))
          volume 0 (1 / 4) := by
        have hc : Continuous (fun x0 : ℝ =>
            (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..(9 / 4 : ℝ), Real.sqrt (2 * f ![x, y0, z0])) +
            (1 / 2 : ℝ) * (∫ y in (0 : ℝ)..(5 / 2 : ℝ), Real.sqrt (2 * f ![x0 + 2, y, z0])) +
            (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..(9 / 4 : ℝ), Real.sqrt (2 * f ![x, y0 + 2, z0])) +
            (1 / 2 : ℝ) * (∫ y in (0 : ℝ)..(5 / 2 : ℝ), Real.sqrt (2 * f ![x0, y, z0]))) :=
          (((continuous_const.add (continuous_const.mul hc2)).add continuous_const).add
            (continuous_const.mul hc4))
        exact hc.intervalIntegrable _ _
      have hm := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (intervalIntegrable_const) hint_rhs (fun x0 hx0 => hpt_box x0 hx0 y0 hy0 z0 hz0)
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
      rw [intervalIntegral.integral_add
          ((intervalIntegrable_const.add (hc2.intervalIntegrable _ _ |>.const_mul _)).add
            intervalIntegrable_const)
          ((hc4.intervalIntegrable _ _).const_mul _),
        intervalIntegral.integral_add
          (intervalIntegrable_const.add ((hc2.intervalIntegrable _ _).const_mul _))
          intervalIntegrable_const,
        intervalIntegral.integral_add intervalIntegrable_const ((hc2.intervalIntegrable _ _).const_mul _),
        intervalIntegral.integral_const, intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm
      simp only [smul_eq_mul, sub_zero] at hm
      dsimp only [I2, I4]
      linarith

    have hstep_y0 : ∀ z0 ∈ Icc (0 : ℝ) (1 / 2),
        (1 / 8 : ℝ) * Real.sqrt 2 ≤
          (1 / 8 : ℝ) * I1 z0 + (1 / 4 : ℝ) * I2 z0 + (1 / 8 : ℝ) * I3 z0 + (1 / 4 : ℝ) * I4 z0 := by
      intro z0 hz0
      have hc1 : Continuous (fun y0 : ℝ => ∫ x in (0 : ℝ)..(9 / 4 : ℝ), Real.sqrt (2 * f ![x, y0, z0])) :=
        hc_param (fun y0 x => Real.sqrt (2 * f ![x, y0, z0]))
          ((continuous_const.mul (hf_cont.comp (continuous_pi fun j => by fin_cases j <;> fun_prop))).sqrt)
      have hc3 : Continuous (fun y0 : ℝ => ∫ x in (0 : ℝ)..(9 / 4 : ℝ), Real.sqrt (2 * f ![x, y0 + 2, z0])) :=
        hc_param (fun y0 x => Real.sqrt (2 * f ![x, y0 + 2, z0]))
          ((continuous_const.mul (hf_cont.comp (continuous_pi fun j => by fin_cases j <;> fun_prop))).sqrt)
      have hc_rhs : Continuous (fun y0 : ℝ =>
          (1 / 8 : ℝ) * (∫ x in (0 : ℝ)..(9 / 4 : ℝ), Real.sqrt (2 * f ![x, y0, z0])) +
          (1 / 2 : ℝ) * I2 z0 +
          (1 / 8 : ℝ) * (∫ x in (0 : ℝ)..(9 / 4 : ℝ), Real.sqrt (2 * f ![x, y0 + 2, z0])) +
          (1 / 2 : ℝ) * I4 z0) :=
        ((((continuous_const.mul hc1).add continuous_const).add
          (continuous_const.mul hc3)).add continuous_const)
      have hm := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        intervalIntegrable_const (hc_rhs.intervalIntegrable _ _) (fun y0 hy0 => hstep_x0 y0 hy0 z0 hz0)
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
      rw [intervalIntegral.integral_add
          ((((hc1.intervalIntegrable _ _).const_mul _).add intervalIntegrable_const).add
            ((hc3.intervalIntegrable _ _).const_mul _))
          intervalIntegrable_const,
        intervalIntegral.integral_add
          (((hc1.intervalIntegrable _ _).const_mul _).add intervalIntegrable_const)
          ((hc3.intervalIntegrable _ _).const_mul _),
        intervalIntegral.integral_add ((hc1.intervalIntegrable _ _).const_mul _) intervalIntegrable_const,
        intervalIntegral.integral_const, intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm
      simp only [smul_eq_mul, sub_zero] at hm
      dsimp only [I1, I3]
      linarith

    have hcI1 : Continuous I1 := by
      have hc_inner : Continuous (fun p : ℝ × ℝ => ∫ x in (0 : ℝ)..(9 / 4 : ℝ), Real.sqrt (2 * f ![x, p.2, p.1])) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          ((continuous_const.mul (hf_cont.comp (continuous_pi fun j => by fin_cases j <;> fun_prop))).sqrt) _ _
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc_inner _ _
    have hcI2 : Continuous I2 := by
      have hc_inner : Continuous (fun p : ℝ × ℝ => ∫ y in (0 : ℝ)..(5 / 2 : ℝ), Real.sqrt (2 * f ![p.2 + 2, y, p.1])) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          ((continuous_const.mul (hf_cont.comp (continuous_pi fun j => by fin_cases j <;> fun_prop))).sqrt) _ _
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc_inner _ _
    have hcI3 : Continuous I3 := by
      have hc_inner : Continuous (fun p : ℝ × ℝ => ∫ x in (0 : ℝ)..(9 / 4 : ℝ), Real.sqrt (2 * f ![x, p.2 + 2, p.1])) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          ((continuous_const.mul (hf_cont.comp (continuous_pi fun j => by fin_cases j <;> fun_prop))).sqrt) _ _
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc_inner _ _
    have hcI4 : Continuous I4 := by
      have hc_inner : Continuous (fun p : ℝ × ℝ => ∫ y in (0 : ℝ)..(5 / 2 : ℝ), Real.sqrt (2 * f ![p.2, y, p.1])) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          ((continuous_const.mul (hf_cont.comp (continuous_pi fun j => by fin_cases j <;> fun_prop))).sqrt) _ _
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc_inner _ _
    have hc_z : Continuous (fun z0 : ℝ =>
        (1 / 8 : ℝ) * I1 z0 + (1 / 4 : ℝ) * I2 z0 + (1 / 8 : ℝ) * I3 z0 + (1 / 4 : ℝ) * I4 z0) :=
      ((((continuous_const.mul hcI1).add (continuous_const.mul hcI2)).add
        (continuous_const.mul hcI3)).add (continuous_const.mul hcI4))
    have hstep_z0 := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      intervalIntegrable_const (hc_z.intervalIntegrable _ _) hstep_y0
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hstep_z0
    rw [intervalIntegral.integral_add
        ((((hcI1.intervalIntegrable _ _).const_mul _).add
          ((hcI2.intervalIntegrable _ _).const_mul _)).add
          ((hcI3.intervalIntegrable _ _).const_mul _))
        ((hcI4.intervalIntegrable _ _).const_mul _),
      intervalIntegral.integral_add
        (((hcI1.intervalIntegrable _ _).const_mul _).add
          ((hcI2.intervalIntegrable _ _).const_mul _))
        ((hcI3.intervalIntegrable _ _).const_mul _),
      intervalIntegral.integral_add
        ((hcI1.intervalIntegrable _ _).const_mul _)
        ((hcI2.intervalIntegrable _ _).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hstep_z0

    have hB1 : (∫ z in (0 : ℝ)..(1 / 2 : ℝ), I1 z) ≤ Real.sqrt 6 * Real.sqrt (∫ p : Vec 3, f p) := by
      have h := box_sqrt_integral_le (a1 := 0) (b1 := 9 / 4) (a2 := 0) (b2 := 1 / 2)
        (a3 := 0) (b3 := 1 / 2) (by norm_num) (by norm_num) (by norm_num) hf_nn hadm hf_cont
      refine h.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by norm_num)) (Real.sqrt_nonneg _))
    have hB3 : (∫ z in (0 : ℝ)..(1 / 2 : ℝ), I3 z) ≤ Real.sqrt 6 * Real.sqrt (∫ p : Vec 3, f p) := by
      have hshift : ∀ z, I3 z = ∫ y in (2 : ℝ)..(5 / 2 : ℝ),
          ∫ x in (0 : ℝ)..(9 / 4 : ℝ), Real.sqrt (2 * f ![x, y, z]) := by
        intro z
        have h52 : (1 / 2 : ℝ) + 2 = 5 / 2 := by norm_num
        have := intervalIntegral.integral_comp_add_right
          (fun y => ∫ x in (0 : ℝ)..(9 / 4 : ℝ), Real.sqrt (2 * f ![x, y, z])) (2 : ℝ)
          (a := 0) (b := 1 / 2)
        rw [zero_add, h52] at this
        exact this
      simp_rw [hshift]
      have h := box_sqrt_integral_le (a1 := 0) (b1 := 9 / 4) (a2 := 2) (b2 := 5 / 2)
        (a3 := 0) (b3 := 1 / 2) (by norm_num) (by norm_num) (by norm_num) hf_nn hadm hf_cont
      refine h.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by norm_num)) (Real.sqrt_nonneg _))
    have hB2 : (∫ z in (0 : ℝ)..(1 / 2 : ℝ), I2 z) ≤ Real.sqrt 6 * Real.sqrt (∫ p : Vec 3, f p) := by
      have hswap : ∀ z, I2 z = ∫ y in (0 : ℝ)..(5 / 2 : ℝ),
          ∫ x in (2 : ℝ)..(9 / 4 : ℝ), Real.sqrt (2 * f ![x, y, z]) := by
        intro z
        have hsh : I2 z = ∫ x in (2 : ℝ)..(9 / 4 : ℝ),
            ∫ y in (0 : ℝ)..(5 / 2 : ℝ), Real.sqrt (2 * f ![x, y, z]) := by
          have h94 : (1 / 4 : ℝ) + 2 = 9 / 4 := by norm_num
          have := intervalIntegral.integral_comp_add_right
            (fun x => ∫ y in (0 : ℝ)..(5 / 2 : ℝ), Real.sqrt (2 * f ![x, y, z])) (2 : ℝ)
            (a := 0) (b := 1 / 4)
          rw [zero_add, h94] at this
          exact this
        rw [hsh]
        simp_rw [intervalIntegral.integral_of_le (by norm_num : (2 : ℝ) ≤ 9 / 4),
          intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 5 / 2)]
        refine MeasureTheory.integral_integral_swap ?_
        rw [Measure.prod_restrict]
        have hc : Continuous (fun q : ℝ × ℝ => Real.sqrt (2 * f ![q.1, q.2, z])) :=
          (continuous_const.mul (hf_cont.comp (continuous_pi fun j => by fin_cases j <;> fun_prop))).sqrt
        exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      simp_rw [hswap]
      have h := box_sqrt_integral_le (a1 := 2) (b1 := 9 / 4) (a2 := 0) (b2 := 5 / 2)
        (a3 := 0) (b3 := 1 / 2) (by norm_num) (by norm_num) (by norm_num) hf_nn hadm hf_cont
      refine h.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by norm_num)) (Real.sqrt_nonneg _))
    have hB4 : (∫ z in (0 : ℝ)..(1 / 2 : ℝ), I4 z) ≤ Real.sqrt 6 * Real.sqrt (∫ p : Vec 3, f p) := by
      have hswap : ∀ z, I4 z = ∫ y in (0 : ℝ)..(5 / 2 : ℝ),
          ∫ x in (0 : ℝ)..(1 / 4 : ℝ), Real.sqrt (2 * f ![x, y, z]) := by
        intro z
        dsimp only [I4]
        simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4),
          intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 5 / 2)]
        refine MeasureTheory.integral_integral_swap ?_
        rw [Measure.prod_restrict]
        have hc : Continuous (fun q : ℝ × ℝ => Real.sqrt (2 * f ![q.1, q.2, z])) :=
          (continuous_const.mul (hf_cont.comp (continuous_pi fun j => by fin_cases j <;> fun_prop))).sqrt
        exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      simp_rw [hswap]
      have h := box_sqrt_integral_le (a1 := 0) (b1 := 1 / 4) (a2 := 0) (b2 := 5 / 2)
        (a3 := 0) (b3 := 1 / 2) (by norm_num) (by norm_num) (by norm_num) hf_nn hadm hf_cont
      refine h.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by norm_num)) (Real.sqrt_nonneg _))
    have hfinal : (1 / 16 : ℝ) * Real.sqrt 2 ≤
        (3 / 4 : ℝ) * Real.sqrt 6 * Real.sqrt (∫ p : Vec 3, f p) := by linarith
    have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (1 / 16 : ℝ) * Real.sqrt 2) hfinal 2
    have hf_int_nn : 0 ≤ ∫ p : Vec 3, f p := integral_nonneg hf_nn
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6), Real.sq_sqrt hf_int_nn] at hsq
    change (1 / 432 : ℝ) ≤ ∫ p : Vec 3, f p
    linarith
  have hinf : (1 / 432 : ℝ) ≤ gaugeReducedInf noncommProfile := by
    unfold gaugeReducedInf
    refine le_csInf ⟨localMassIntegral3 (gaugeTransform3 gaugeMapOne noncommProfile),
      ⟨gaugeMapOne, noncommProfile_admissible_one, rfl⟩⟩ ?_
    rintro _ ⟨g, hadm, rfl⟩
    exact hbound g hadm
  refine ⟨hbound, hinf, fun lam hlam => ?_⟩
  rw [scaleField_gauge_reduced_inf hlam, mul_comm]
  exact mul_le_mul_of_nonneg_left hinf (inv_pos.mpr hlam).le

theorem scaling_incompatibility_with_remainders
    {W rG rC : ℝ → ℝ} {μ μC ν IB M : ℝ} (hν : 0 < ν) (hM : 0 < M) (hIB : 0 ≤ IB)
    (hG : ∀ lam > 0, |W lam - μ * lam * IB| ≤ rG lam)
    (hC : ∀ lam > 0, |W lam - (ν * lam⁻¹ * M + μC * lam * IB)| ≤ rC lam) :
    (∀ lam > 0, ν * M * lam⁻¹ - |μ - μC| * IB * lam ≤ rG lam + rC lam) ∧
    ¬ Tendsto (fun lam => lam * (rG lam + rC lam)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hsep : ∀ lam > 0, ν * M * lam⁻¹ - |μ - μC| * IB * lam ≤ rG lam + rC lam := by
    intro lam hlam
    have htri : |ν * M * lam⁻¹ + (μC - μ) * IB * lam| ≤ rG lam + rC lam := by
      have hrew : ν * M * lam⁻¹ + (μC - μ) * IB * lam =
          (W lam - μ * lam * IB) - (W lam - (ν * lam⁻¹ * M + μC * lam * IB)) := by ring
      rw [hrew]
      exact (abs_sub _ _).trans (add_le_add (hG lam hlam) (hC lam hlam))
    have hlow : ν * M * lam⁻¹ - |μ - μC| * IB * lam ≤ |ν * M * lam⁻¹ + (μC - μ) * IB * lam| := by
      have hle := le_abs_self (ν * M * lam⁻¹ + (μC - μ) * IB * lam)
      have habs : (μ - μC) * (IB * lam) ≤ |μ - μC| * (IB * lam) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hIB hlam.le)
      linarith
    exact hlow.trans htri
  refine ⟨hsep, fun hlim => ?_⟩
  have hνM : 0 < ν * M := mul_pos hν hM
  have hlt : ∀ᶠ lam in 𝓝[>] (0 : ℝ), lam * (rG lam + rC lam) < ν * M / 2 :=
    hlim.eventually (gt_mem_nhds (half_pos hνM))
  have hsq : Tendsto (fun lam : ℝ => |μ - μC| * IB * lam ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 : Tendsto (fun lam : ℝ => lam) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (h0.pow 2).const_mul (|μ - μC| * IB)
  have hsmall : ∀ᶠ lam in 𝓝[>] (0 : ℝ), |μ - μC| * IB * lam ^ 2 < ν * M / 2 :=
    hsq.eventually (gt_mem_nhds (half_pos hνM))
  have hcomb : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      0 < lam ∧ lam * (rG lam + rC lam) < ν * M / 2 ∧ |μ - μC| * IB * lam ^ 2 < ν * M / 2 := by
    filter_upwards [self_mem_nhdsWithin, hlt, hsmall] with lam hlam h1 h2
    exact ⟨hlam, h1, h2⟩
  obtain ⟨lam, hlam, h1, h2⟩ := hcomb.exists
  have hmul := mul_le_mul_of_nonneg_left (hsep lam hlam) hlam.le
  have hsimp : lam * (ν * M * lam⁻¹ - |μ - μC| * IB * lam) =
      ν * M - |μ - μC| * IB * lam ^ 2 := by
    field_simp [hlam.ne']
  rw [hsimp] at hmul
  linarith

end YMMassGap.Infrared
