module

public import MassGap.Defs
public import MassGap.Quantum.OSReconstruction
public import MassGap.Quantum.SU2Harmonic
public import MassGap.ClassicalResult.AsymptoticFreedom
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

set_option autoImplicit false
noncomputable section

open Filter Topology MeasureTheory Set
open scoped BigOperators ENNReal RealInnerProductSpace

namespace YMMassGap

section FunctionalInequalities

def BoundedMeasurable {Ω : Type*} [MeasurableSpace Ω] (f : Ω → ℝ) : Prop :=
  Measurable f ∧ ∃ B : ℝ, ∀ x, |f x| ≤ B

lemma BoundedMeasurable.measurable {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ}
    (hf : BoundedMeasurable f) : Measurable f := hf.1

lemma BoundedMeasurable.integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : BoundedMeasurable f) : Integrable f μ := by
  rcases hf with ⟨hm, B, hB⟩
  exact Integrable.of_bound hm.aestronglyMeasurable B
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hB x)

lemma BoundedMeasurable.const {Ω : Type*} [MeasurableSpace Ω] (c : ℝ) :
    BoundedMeasurable (fun _ : Ω => c) :=
  ⟨measurable_const, |c|, fun _ => le_rfl⟩

lemma BoundedMeasurable.add {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ}
    (hf : BoundedMeasurable f) (hg : BoundedMeasurable g) :
    BoundedMeasurable (fun x => f x + g x) := by
  rcases hf with ⟨hmf, Bf, hBf⟩
  rcases hg with ⟨hmg, Bg, hBg⟩
  refine ⟨hmf.add hmg, Bf + Bg, fun x => ?_⟩
  exact (abs_add_le _ _).trans (add_le_add (hBf x) (hBg x))

lemma BoundedMeasurable.sub {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ}
    (hf : BoundedMeasurable f) (hg : BoundedMeasurable g) :
    BoundedMeasurable (fun x => f x - g x) := by
  rcases hf with ⟨hmf, Bf, hBf⟩
  rcases hg with ⟨hmg, Bg, hBg⟩
  refine ⟨hmf.sub hmg, Bf + Bg, fun x => ?_⟩
  exact (abs_sub _ _).trans (add_le_add (hBf x) (hBg x))

lemma BoundedMeasurable.mul {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ}
    (hf : BoundedMeasurable f) (hg : BoundedMeasurable g) :
    BoundedMeasurable (fun x => f x * g x) := by
  rcases hf with ⟨hmf, Bf, hBf⟩
  rcases hg with ⟨hmg, Bg, hBg⟩
  refine ⟨hmf.mul hmg, max Bf 0 * max Bg 0, fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul ((hBf x).trans (le_max_left _ _)) ((hBg x).trans (le_max_left _ _))
    (abs_nonneg _) (le_max_right _ _)

lemma BoundedMeasurable.sq {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ}
    (hf : BoundedMeasurable f) : BoundedMeasurable (fun x => (f x) ^ 2) := by
  have heq : (fun x => (f x) ^ 2) = fun x => f x * f x := funext fun x => pow_two (f x)
  rw [heq]
  exact hf.mul hf

lemma BoundedMeasurable.comp_measurable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {f : Ω₂ → ℝ} (hf : BoundedMeasurable f) {φ : Ω₁ → Ω₂} (hφ : Measurable φ) :
    BoundedMeasurable (fun x => f (φ x)) := by
  rcases hf with ⟨hm, B, hB⟩
  exact ⟨hm.comp hφ, B, fun x => hB (φ x)⟩

lemma BoundedMeasurable.integral_prod_right {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₂]
    {f : Ω₁ × Ω₂ → ℝ} (hf : BoundedMeasurable f) :
    BoundedMeasurable (fun x => ∫ y, f (x, y) ∂μ₂) := by
  rcases hf with ⟨hm, B, hB⟩
  refine ⟨hm.stronglyMeasurable.integral_prod_right'.measurable, max B 0, fun x => ?_⟩
  have hB' : ∀ y, |f (x, y)| ≤ max B 0 := fun y => (hB (x, y)).trans (le_max_left _ _)
  have hint : Integrable (fun y => |f (x, y)|) μ₂ := by
    have hfx : Measurable (fun y => f (x, y)) := hm.comp (measurable_const.prodMk measurable_id)
    exact BoundedMeasurable.integrable ⟨continuous_abs.measurable.comp hfx, max B 0, fun y => by
      simpa [abs_abs] using hB' y⟩
  calc
    |∫ y, f (x, y) ∂μ₂| ≤ ∫ y, |f (x, y)| ∂μ₂ := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y => f (x, y))
    _ ≤ ∫ _y, max B 0 ∂μ₂ := integral_mono hint (integrable_const _) hB'
    _ = max B 0 := by simp

def probVariance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) : ℝ :=
  ∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ

theorem probVariance_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) :
    0 ≤ probVariance μ f :=
  integral_nonneg fun _ => sq_nonneg _

theorem probVariance_const {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (c : ℝ) :
    probVariance μ (fun _ => c) = 0 := by
  simp [probVariance]

theorem integral_sq_sub_eq_probVariance_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : BoundedMeasurable f) (a : ℝ) :
    ∫ x, (f x - a) ^ 2 ∂μ = probVariance μ f + (∫ y, f y ∂μ - a) ^ 2 := by
  set m : ℝ := ∫ y, f y ∂μ
  have h1 : BoundedMeasurable (fun x => (f x - m) ^ 2) := (hf.sub (.const m)).sq
  have h2 : BoundedMeasurable (fun x => 2 * (m - a) * (f x - m)) :=
    (BoundedMeasurable.const (2 * (m - a))).mul (hf.sub (.const m))
  have h3 : BoundedMeasurable (fun _ : Ω => (m - a) ^ 2) := .const _
  have hpoint : (fun x => (f x - a) ^ 2) =
      fun x => ((f x - m) ^ 2 + 2 * (m - a) * (f x - m)) + (m - a) ^ 2 := by
    funext x; ring
  rw [hpoint, integral_add (h1.add h2).integrable h3.integrable,
    integral_add h1.integrable h2.integrable]
  have hcross : ∫ x, 2 * (m - a) * (f x - m) ∂μ = 0 := by
    rw [integral_const_mul, integral_sub hf.integrable (integrable_const m)]
    simp [m]
  rw [hcross, add_zero]
  simp [probVariance, m]

theorem probVariance_le_sq_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : BoundedMeasurable f) (a : ℝ) :
    probVariance μ f ≤ ∫ x, (f x - a) ^ 2 ∂μ := by
  rw [integral_sq_sub_eq_probVariance_add hf a]
  linarith [sq_nonneg (∫ y, f y ∂μ - a)]

theorem probVariance_eq_sub_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : BoundedMeasurable f) :
    probVariance μ f = ∫ x, (f x) ^ 2 ∂μ - (∫ y, f y ∂μ) ^ 2 := by
  have h := integral_sq_sub_eq_probVariance_add (μ := μ) hf 0
  simp only [sub_zero] at h
  linarith

theorem sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : BoundedMeasurable f) :
    (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, (f x) ^ 2 ∂μ := by
  have hnn := probVariance_nonneg μ f
  rw [probVariance_eq_sub_sq hf] at hnn
  linarith

def HasPoincare {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Γ : (Ω → ℝ) → (Ω → ℝ)) (c : ℝ) : Prop :=
  0 < c ∧ ∀ f : Ω → ℝ, BoundedMeasurable f → c * probVariance μ f ≤ ∫ x, Γ f x ∂μ

def tiltedMeasure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (V : Ω → ℝ) : Measure Ω :=
  (ENNReal.ofReal (∫ x, Real.exp (-V x) ∂μ))⁻¹ •
    μ.withDensity (fun x => ENNReal.ofReal (Real.exp (-V x)))

private lemma tiltedWeight_boundedMeasurable {Ω : Type*} [MeasurableSpace Ω]
    {V : Ω → ℝ} {m : ℝ} (hV : Measurable V) (hV_lo : ∀ x, m ≤ V x) :
    BoundedMeasurable (fun x => Real.exp (-V x)) := by
  refine ⟨Real.continuous_exp.measurable.comp hV.neg, Real.exp (-m), fun x => ?_⟩
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (neg_le_neg (hV_lo x))

lemma tiltedPartition_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {V : Ω → ℝ} {m M : ℝ}
    (hV : Measurable V) (hV_lo : ∀ x, m ≤ V x) (hV_hi : ∀ x, V x ≤ M) :
    0 < ∫ x, Real.exp (-V x) ∂μ := by
  have hw : BoundedMeasurable (fun x => Real.exp (-V x)) :=
    tiltedWeight_boundedMeasurable hV hV_lo
  have hle : ∫ _x, Real.exp (-M) ∂μ ≤ ∫ x, Real.exp (-V x) ∂μ :=
    integral_mono (integrable_const _) hw.integrable fun x =>
      Real.exp_le_exp.mpr (neg_le_neg (hV_hi x))
  simp only [integral_const, probReal_univ, one_smul] at hle
  exact (Real.exp_pos (-M)).trans_le hle

theorem isProbabilityMeasure_tiltedMeasure {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {V : Ω → ℝ} {m M : ℝ}
    (hV : Measurable V) (hV_lo : ∀ x, m ≤ V x) (hV_hi : ∀ x, V x ≤ M) :
    IsProbabilityMeasure (tiltedMeasure μ V) := by
  constructor
  have hZpos : 0 < ∫ x, Real.exp (-V x) ∂μ := tiltedPartition_pos hV hV_lo hV_hi
  have hw : BoundedMeasurable (fun x => Real.exp (-V x)) :=
    tiltedWeight_boundedMeasurable hV hV_lo
  have hdens : μ.withDensity (fun x => ENNReal.ofReal (Real.exp (-V x))) Set.univ =
      ENNReal.ofReal (∫ x, Real.exp (-V x) ∂μ) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (ofReal_integral_eq_lintegral_ofReal hw.integrable
      (ae_of_all _ fun x => (Real.exp_pos _).le)).symm
  simp only [tiltedMeasure, smul_apply, smul_eq_mul, hdens]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hZpos).ne' ENNReal.ofReal_ne_top

theorem integral_tiltedMeasure {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {V : Ω → ℝ} {m M : ℝ}
    (hV : Measurable V) (hV_lo : ∀ x, m ≤ V x) (hV_hi : ∀ x, V x ≤ M)
    (g : Ω → ℝ) :
    ∫ x, g x ∂(tiltedMeasure μ V) =
      (∫ y, Real.exp (-V y) ∂μ)⁻¹ * ∫ x, Real.exp (-V x) * g x ∂μ := by
  have hZpos : 0 < ∫ y, Real.exp (-V y) ∂μ := tiltedPartition_pos hV hV_lo hV_hi
  unfold tiltedMeasure
  rw [integral_smul_measure]
  have hf_meas : Measurable (fun x => ENNReal.ofReal (Real.exp (-V x))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp hV.neg)
  have hf_top : ∀ᵐ x ∂μ, ENNReal.ofReal (Real.exp (-V x)) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hf_meas hf_top g]
  have htoReal : ((ENNReal.ofReal (∫ y, Real.exp (-V y) ∂μ))⁻¹).toReal =
      (∫ y, Real.exp (-V y) ∂μ)⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hZpos.le]
  rw [htoReal, smul_eq_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]

theorem holley_stroock_poincare {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Γ : (Ω → ℝ) → (Ω → ℝ)} {c m M : ℝ} {V : Ω → ℝ}
    (hP : HasPoincare μ Γ c)
    (hΓ_nonneg : ∀ f, BoundedMeasurable f → ∀ x, 0 ≤ Γ f x)
    (hV : Measurable V) (hV_lo : ∀ x, m ≤ V x) (hV_hi : ∀ x, V x ≤ M) :
    HasPoincare (tiltedMeasure μ V) Γ (c * Real.exp (-(M - m))) := by
  have : IsProbabilityMeasure (tiltedMeasure μ V) :=
    isProbabilityMeasure_tiltedMeasure hV hV_lo hV_hi
  have hZpos : 0 < ∫ y, Real.exp (-V y) ∂μ := tiltedPartition_pos hV hV_lo hV_hi
  refine ⟨mul_pos hP.1 (Real.exp_pos _), fun f hf => ?_⟩
  set a : ℝ := ∫ y, f y ∂μ
  have hfa : BoundedMeasurable (fun x => (f x - a) ^ 2) := (hf.sub (.const a)).sq
  have hw : BoundedMeasurable (fun x => Real.exp (-V x)) :=
    tiltedWeight_boundedMeasurable hV hV_lo
  have hvar_le : probVariance (tiltedMeasure μ V) f ≤
      (∫ y, Real.exp (-V y) ∂μ)⁻¹ * Real.exp (-m) * probVariance μ f := by
    have h1 := probVariance_le_sq_sub (μ := tiltedMeasure μ V) hf a
    rw [integral_tiltedMeasure hV hV_lo hV_hi] at h1
    have h2 : ∫ x, Real.exp (-V x) * (f x - a) ^ 2 ∂μ ≤
        ∫ x, Real.exp (-m) * (f x - a) ^ 2 ∂μ := by
      refine integral_mono (hw.mul hfa).integrable ((BoundedMeasurable.const _).mul hfa).integrable
        fun x => mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg (hV_lo x))) (sq_nonneg _)
    rw [integral_const_mul] at h2
    calc
      probVariance (tiltedMeasure μ V) f
          ≤ (∫ y, Real.exp (-V y) ∂μ)⁻¹ * ∫ x, Real.exp (-V x) * (f x - a) ^ 2 ∂μ := h1
      _ ≤ (∫ y, Real.exp (-V y) ∂μ)⁻¹ * (Real.exp (-m) * probVariance μ f) :=
            mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hZpos.le)
      _ = (∫ y, Real.exp (-V y) ∂μ)⁻¹ * Real.exp (-m) * probVariance μ f := by ring
  by_cases hint : Integrable (Γ f) μ
  · have hprod_int : Integrable (fun x => Real.exp (-V x) * Γ f x) μ := by
      refine Integrable.mono' (hint.const_mul (Real.exp (-m))) ?_ (ae_of_all _ fun x => ?_)
      · exact hw.measurable.aestronglyMeasurable.mul hint.aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
          abs_of_nonneg (hΓ_nonneg f hf x)]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg (hV_lo x)))
          (hΓ_nonneg f hf x)
    have hrhs_ge : (∫ y, Real.exp (-V y) ∂μ)⁻¹ * Real.exp (-M) * ∫ x, Γ f x ∂μ ≤
        ∫ x, Γ f x ∂(tiltedMeasure μ V) := by
      rw [integral_tiltedMeasure hV hV_lo hV_hi]
      have h2 : ∫ x, Real.exp (-M) * Γ f x ∂μ ≤ ∫ x, Real.exp (-V x) * Γ f x ∂μ :=
        integral_mono (hint.const_mul _) hprod_int fun x =>
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg (hV_hi x)))
            (hΓ_nonneg f hf x)
      rw [integral_const_mul] at h2
      calc
        (∫ y, Real.exp (-V y) ∂μ)⁻¹ * Real.exp (-M) * ∫ x, Γ f x ∂μ
            = (∫ y, Real.exp (-V y) ∂μ)⁻¹ * (Real.exp (-M) * ∫ x, Γ f x ∂μ) := by ring
        _ ≤ (∫ y, Real.exp (-V y) ∂μ)⁻¹ * ∫ x, Real.exp (-V x) * Γ f x ∂μ :=
              mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hZpos.le)
    have hexp : Real.exp (-(M - m)) * Real.exp (-m) = Real.exp (-M) := by
      rw [← Real.exp_add]; congr 1; ring
    have hP_f := hP.2 f hf
    calc
      c * Real.exp (-(M - m)) * probVariance (tiltedMeasure μ V) f
          ≤ c * Real.exp (-(M - m)) *
              ((∫ y, Real.exp (-V y) ∂μ)⁻¹ * Real.exp (-m) * probVariance μ f) :=
            mul_le_mul_of_nonneg_left hvar_le (mul_nonneg hP.1.le (Real.exp_pos _).le)
      _ = (∫ y, Real.exp (-V y) ∂μ)⁻¹ * Real.exp (-M) * (c * probVariance μ f) := by
            linear_combination (∫ y, Real.exp (-V y) ∂μ)⁻¹ * c * probVariance μ f * hexp
      _ ≤ (∫ y, Real.exp (-V y) ∂μ)⁻¹ * Real.exp (-M) * ∫ x, Γ f x ∂μ :=
            mul_le_mul_of_nonneg_left hP_f (mul_nonneg (inv_nonneg.mpr hZpos.le) (Real.exp_pos _).le)
      _ ≤ ∫ x, Γ f x ∂(tiltedMeasure μ V) := hrhs_ge
  · have hzero : ∫ x, Γ f x ∂μ = 0 := integral_undef hint
    have hP_f := hP.2 f hf
    rw [hzero] at hP_f
    have hvar_mu : probVariance μ f = 0 := by
      have hnn := probVariance_nonneg μ f
      nlinarith [hP.1]
    have hvar_nu : probVariance (tiltedMeasure μ V) f = 0 := by
      have hnn := probVariance_nonneg (tiltedMeasure μ V) f
      rw [hvar_mu, mul_zero] at hvar_le
      linarith
    rw [hvar_nu, mul_zero]
    exact integral_nonneg (hΓ_nonneg f hf)

theorem poincare_tensor_prod {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {Γ₁ : (Ω₁ → ℝ) → (Ω₁ → ℝ)} {Γ₂ : (Ω₂ → ℝ) → (Ω₂ → ℝ)} {c₁ c₂ : ℝ}
    (h₁ : HasPoincare μ₁ Γ₁ c₁) (h₂ : HasPoincare μ₂ Γ₂ c₂)
    (hΓ₁_int : ∀ f : Ω₁ × Ω₂ → ℝ, BoundedMeasurable f →
      Integrable (fun p : Ω₁ × Ω₂ => Γ₁ (fun x => f (x, p.2)) p.1) (μ₁.prod μ₂))
    (hΓ₂_int : ∀ f : Ω₁ × Ω₂ → ℝ, BoundedMeasurable f →
      Integrable (fun p : Ω₁ × Ω₂ => Γ₂ (fun y => f (p.1, y)) p.2) (μ₁.prod μ₂))
    (hΓ₁_jensen : ∀ f : Ω₁ × Ω₂ → ℝ, BoundedMeasurable f →
      ∫ x, Γ₁ (fun x' => ∫ y, f (x', y) ∂μ₂) x ∂μ₁ ≤
        ∫ p, Γ₁ (fun x' => f (x', p.2)) p.1 ∂(μ₁.prod μ₂)) :
    HasPoincare (μ₁.prod μ₂)
      (fun f p => Γ₁ (fun x => f (x, p.2)) p.1 + Γ₂ (fun y => f (p.1, y)) p.2)
      (min c₁ c₂) := by
  refine ⟨lt_min h₁.1 h₂.1, fun f hf => ?_⟩
  let g : Ω₁ → ℝ := fun x => ∫ y, f (x, y) ∂μ₂
  have hg : BoundedMeasurable g := hf.integral_prod_right
  set m : ℝ := ∫ p, f p ∂(μ₁.prod μ₂)
  have hm : m = ∫ x, g x ∂μ₁ := integral_prod f hf.integrable
  have hslice : ∀ x : Ω₁, BoundedMeasurable (fun y => f (x, y)) := fun x =>
    hf.comp_measurable (measurable_const.prodMk measurable_id)
  have hvar_slice_bm : BoundedMeasurable (fun x => probVariance μ₂ (fun y => f (x, y))) := by
    have heq : (fun x => probVariance μ₂ (fun y => f (x, y))) =
        fun x => (∫ y, (f (x, y)) ^ 2 ∂μ₂) - (g x) ^ 2 := by
      funext x
      exact probVariance_eq_sub_sq (hslice x)
    rw [heq]
    exact hf.sq.integral_prod_right.sub hg.sq

  have htotal : probVariance (μ₁.prod μ₂) f =
      (∫ x, probVariance μ₂ (fun y => f (x, y)) ∂μ₁) + probVariance μ₁ g := by
    have hsq_bm : BoundedMeasurable (fun p : Ω₁ × Ω₂ => (f p - m) ^ 2) := (hf.sub (.const m)).sq
    change ∫ p, (f p - m) ^ 2 ∂(μ₁.prod μ₂) = _
    rw [integral_prod _ hsq_bm.integrable]
    have hinner : (fun x => ∫ y, (f (x, y) - m) ^ 2 ∂μ₂) =
        fun x => probVariance μ₂ (fun y => f (x, y)) + (g x - m) ^ 2 := by
      funext x
      exact integral_sq_sub_eq_probVariance_add (hslice x) m
    rw [hinner, integral_add hvar_slice_bm.integrable ((hg.sub (.const m)).sq).integrable]
    congr 1
    simp [probVariance, hm]
  have hterm1 : c₁ * probVariance μ₁ g ≤
      ∫ p, Γ₁ (fun x => f (x, p.2)) p.1 ∂(μ₁.prod μ₂) :=
    (h₁.2 g hg).trans (hΓ₁_jensen f hf)
  have hterm2 : c₂ * ∫ x, probVariance μ₂ (fun y => f (x, y)) ∂μ₁ ≤
      ∫ p, Γ₂ (fun y => f (p.1, y)) p.2 ∂(μ₁.prod μ₂) := by
    have hpt : ∀ x : Ω₁,
        c₂ * probVariance μ₂ (fun y => f (x, y)) ≤ ∫ y, Γ₂ (fun y' => f (x, y')) y ∂μ₂ :=
      fun x => h₂.2 (fun y => f (x, y)) (hslice x)
    have hmono := integral_mono (hvar_slice_bm.integrable.const_mul c₂)
      (hΓ₂_int f hf).integral_prod_left hpt
    rw [integral_const_mul] at hmono
    rwa [← integral_prod _ (hΓ₂_int f hf)] at hmono
  have hvar1_nn : 0 ≤ probVariance μ₁ g := probVariance_nonneg μ₁ g
  have hvar2_nn : 0 ≤ ∫ x, probVariance μ₂ (fun y => f (x, y)) ∂μ₁ :=
    integral_nonneg fun x => probVariance_nonneg μ₂ (fun y => f (x, y))
  rw [htotal, mul_add, integral_add (hΓ₁_int f hf) (hΓ₂_int f hf)]
  have hm1 : min c₁ c₂ * probVariance μ₁ g ≤ c₁ * probVariance μ₁ g :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) hvar1_nn
  have hm2 : min c₁ c₂ * ∫ x, probVariance μ₂ (fun y => f (x, y)) ∂μ₁ ≤
      c₂ * ∫ x, probVariance μ₂ (fun y => f (x, y)) ∂μ₁ :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hvar2_nn
  linarith

def glauberGamma {N : ℕ} {Ω : Fin N → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) (f : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) : ℝ :=
  ∑ i : Fin N, probVariance (μ i) (fun y => f (Function.update x i y))

private lemma measurable_update_pair {N : ℕ} {Ω : Fin N → Type*} [∀ i, MeasurableSpace (Ω i)]
    (i : Fin N) :
    Measurable (fun p : (∀ j, Ω j) × Ω i => Function.update p.1 i p.2) := by
  refine measurable_pi_iff.mpr fun k => ?_
  by_cases hk : k = i
  · subst hk
    simpa [Function.update_self] using measurable_snd
  · have heq : (fun p : (∀ j, Ω j) × Ω i => Function.update p.1 i p.2 k) =
        (fun f : ∀ j, Ω j => f k) ∘ Prod.fst :=
      funext fun p => Function.update_of_ne hk p.2 p.1
    rw [heq]
    exact (measurable_pi_apply k).comp measurable_fst

lemma glauberGamma_boundedMeasurable {N : ℕ} {Ω : Fin N → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, Ω i) → ℝ} (hf : BoundedMeasurable f) :
    BoundedMeasurable (glauberGamma μ f) := by
  have hterm : ∀ i : Fin N,
      BoundedMeasurable (fun x : ∀ j, Ω j => probVariance (μ i) (fun y => f (Function.update x i y))) := by
    intro i
    have hcomp : BoundedMeasurable (fun p : (∀ j, Ω j) × Ω i => f (Function.update p.1 i p.2)) :=
      hf.comp_measurable (measurable_update_pair i)
    have heq : (fun x : ∀ j, Ω j => probVariance (μ i) (fun y => f (Function.update x i y))) =
        fun x => (∫ y, (f (Function.update x i y)) ^ 2 ∂μ i) -
          (∫ y, f (Function.update x i y) ∂μ i) ^ 2 := by
      funext x
      exact probVariance_eq_sub_sq
        (hcomp.comp_measurable (measurable_const.prodMk measurable_id))
    rw [heq]
    exact hcomp.sq.integral_prod_right.sub hcomp.integral_prod_right.sq
  unfold glauberGamma
  refine Finset.induction_on (Finset.univ : Finset (Fin N)) ?_ ?_
  · simpa using BoundedMeasurable.const 0
  · intro a s ha ih
    have heq : (fun x : ∀ j, Ω j => ∑ i ∈ insert a s, probVariance (μ i) (fun y => f (Function.update x i y))) =
        fun x => probVariance (μ a) (fun y => f (Function.update x a y)) +
          ∑ i ∈ s, probVariance (μ i) (fun y => f (Function.update x i y)) :=
      funext fun x => Finset.sum_insert ha
    rw [heq]
    exact (hterm a).add ih

private lemma probVariance_integral_le {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {f : Ω₁ × Ω₂ → ℝ} (hf : BoundedMeasurable f) :
    probVariance μ₁ (fun x => ∫ y, f (x, y) ∂μ₂) ≤
      ∫ y, probVariance μ₁ (fun x => f (x, y)) ∂μ₂ := by
  let my : Ω₂ → ℝ := fun y => ∫ x, f (x, y) ∂μ₁
  have hmy : BoundedMeasurable my :=
    (hf.comp_measurable measurable_swap).integral_prod_right
  have hm_eq : ∫ x, (∫ y, f (x, y) ∂μ₂) ∂μ₁ = ∫ y, my y ∂μ₂ := by
    rw [← integral_prod f hf.integrable, integral_prod_symm f hf.integrable]
  have hsub_bm : BoundedMeasurable (fun p : Ω₁ × Ω₂ => f p - my p.2) :=
    hf.sub (hmy.comp_measurable measurable_snd)
  have hpt : ∀ x : Ω₁,
      ((∫ y, f (x, y) ∂μ₂) - ∫ x', (∫ y, f (x', y) ∂μ₂) ∂μ₁) ^ 2 ≤
        ∫ y, (f (x, y) - my y) ^ 2 ∂μ₂ := by
    intro x
    have hf_slice : BoundedMeasurable (fun y => f (x, y)) :=
      hf.comp_measurable (measurable_const.prodMk measurable_id)
    have hslice : BoundedMeasurable (fun y => f (x, y) - my y) :=
      hf_slice.sub hmy
    have hlin : ∫ y, (f (x, y) - my y) ∂μ₂ =
        (∫ y, f (x, y) ∂μ₂) - ∫ x', (∫ y, f (x', y) ∂μ₂) ∂μ₁ := by
      rw [integral_sub hf_slice.integrable hmy.integrable, hm_eq]
    rw [← hlin]
    exact sq_integral_le_integral_sq hslice
  have h1 : Integrable (fun x => ((∫ y, f (x, y) ∂μ₂) - ∫ x', (∫ y, f (x', y) ∂μ₂) ∂μ₁) ^ 2) μ₁ :=
    ((hf.integral_prod_right.sub (.const _)).sq).integrable
  have h2 : Integrable (fun x => ∫ y, (f (x, y) - my y) ^ 2 ∂μ₂) μ₁ :=
    hsub_bm.sq.integrable.integral_prod_left
  calc
    probVariance μ₁ (fun x => ∫ y, f (x, y) ∂μ₂)
        ≤ ∫ x, (∫ y, (f (x, y) - my y) ^ 2 ∂μ₂) ∂μ₁ := integral_mono h1 h2 hpt
    _ = ∫ p, (f p - my p.2) ^ 2 ∂(μ₁.prod μ₂) := (integral_prod _ hsub_bm.sq.integrable).symm
    _ = ∫ y, (∫ x, (f (x, y) - my y) ^ 2 ∂μ₁) ∂μ₂ := integral_prod_symm _ hsub_bm.sq.integrable
    _ = ∫ y, probVariance μ₁ (fun x => f (x, y)) ∂μ₂ := rfl

theorem poincare_product_glauber : ∀ (N : ℕ) {Ω : Fin N → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)],
    HasPoincare (Measure.pi μ) (glauberGamma μ) 1
  | 0, Ω, _, μ, _ => by
    refine ⟨zero_lt_one, fun f _ => ?_⟩
    have hconst : ∀ x y : ∀ i : Fin 0, Ω i, f x = f y := fun x y => by
      congr 1; funext i; exact Fin.elim0 i
    have hx0 : ∀ x : ∀ i : Fin 0, Ω i, f x - ∫ y, f y ∂Measure.pi μ = 0 := fun x => by
      have hEq : (fun y : ∀ i : Fin 0, Ω i => f y) = fun _ => f x :=
        funext fun y => hconst y x
      rw [hEq]
      simp
    simp [probVariance, glauberGamma, hx0]
  | N + 1, Ω, _, μ, _ => by
    let μ' : ∀ j : Fin N, Measure (Ω j.succ) := fun j => μ j.succ
    have ih : HasPoincare (Measure.pi μ') (glauberGamma μ') 1 := poincare_product_glauber N μ'
    let Γ₁ : (Ω 0 → ℝ) → (Ω 0 → ℝ) := fun g _ => probVariance (μ 0) g
    have h₁ : HasPoincare (μ 0) Γ₁ 1 := by
      refine ⟨zero_lt_one, fun g _ => ?_⟩
      simp [Γ₁]
    have hprod : HasPoincare ((μ 0).prod (Measure.pi μ'))
        (fun h p => Γ₁ (fun x => h (x, p.2)) p.1 +
          glauberGamma μ' (fun y => h (p.1, y)) p.2) (min 1 1) := by
      refine poincare_tensor_prod h₁ ih ?_ ?_ ?_
      · intro h hh
        have hvar_bm : BoundedMeasurable (fun v : ∀ j : Fin N, Ω j.succ =>
            probVariance (μ 0) (fun x => h (x, v))) := by
          have hswap : BoundedMeasurable (fun q : (∀ j : Fin N, Ω j.succ) × Ω 0 => h (q.2, q.1)) :=
            hh.comp_measurable measurable_swap
          have heq : (fun v : ∀ j : Fin N, Ω j.succ => probVariance (μ 0) (fun x => h (x, v))) =
              fun v => (∫ x, (h (x, v)) ^ 2 ∂μ 0) - (∫ x, h (x, v) ∂μ 0) ^ 2 := by
            funext v
            exact probVariance_eq_sub_sq
              (hh.comp_measurable (measurable_id.prodMk measurable_const))
          rw [heq]
          exact hswap.sq.integral_prod_right.sub hswap.integral_prod_right.sq
        exact (hvar_bm.comp_measurable measurable_snd).integrable
      · intro h hh
        have hsum_bm : BoundedMeasurable
            (fun p : Ω 0 × (∀ j : Fin N, Ω j.succ) =>
              glauberGamma μ' (fun y => h (p.1, y)) p.2) := by
          have hterm : ∀ j : Fin N, BoundedMeasurable
              (fun p : Ω 0 × (∀ k : Fin N, Ω k.succ) =>
                probVariance (μ' j) (fun y => h (p.1, Function.update p.2 j y))) := by
            intro j
            have hupd : Measurable (fun q : (Ω 0 × (∀ k : Fin N, Ω k.succ)) × Ω j.succ =>
                (q.1.1, Function.update q.1.2 j q.2)) :=
              (measurable_fst.comp measurable_fst).prodMk
                ((measurable_update_pair j).comp
                  ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
            have hcomp : BoundedMeasurable
                (fun q : (Ω 0 × (∀ k : Fin N, Ω k.succ)) × Ω j.succ =>
                  h (q.1.1, Function.update q.1.2 j q.2)) :=
              hh.comp_measurable hupd
            have heq : (fun p : Ω 0 × (∀ k : Fin N, Ω k.succ) =>
                  probVariance (μ' j) (fun y => h (p.1, Function.update p.2 j y))) =
                fun p => (∫ y, (h (p.1, Function.update p.2 j y)) ^ 2 ∂μ' j) -
                  (∫ y, h (p.1, Function.update p.2 j y) ∂μ' j) ^ 2 := by
              funext p
              exact probVariance_eq_sub_sq
                (hcomp.comp_measurable (measurable_const.prodMk measurable_id))
            rw [heq]
            exact hcomp.sq.integral_prod_right.sub hcomp.integral_prod_right.sq
          change BoundedMeasurable (fun p : Ω 0 × (∀ k : Fin N, Ω k.succ) => ∑ j : Fin N,
            probVariance (μ' j) (fun y => h (p.1, Function.update p.2 j y)))
          refine Finset.induction_on (Finset.univ : Finset (Fin N)) ?_ ?_
          · simpa using BoundedMeasurable.const 0
          · intro a s ha ihs
            have heq : (fun p : Ω 0 × (∀ k : Fin N, Ω k.succ) => ∑ j ∈ insert a s,
                probVariance (μ' j) (fun y => h (p.1, Function.update p.2 j y))) =
                fun p => probVariance (μ' a) (fun y => h (p.1, Function.update p.2 a y)) +
                  ∑ j ∈ s, probVariance (μ' j) (fun y => h (p.1, Function.update p.2 j y)) :=
              funext fun p => Finset.sum_insert ha
            rw [heq]
            exact (hterm a).add ihs
        exact hsum_bm.integrable
      · intro h hh
        have hvar_bm : BoundedMeasurable (fun v : ∀ j : Fin N, Ω j.succ =>
            probVariance (μ 0) (fun x => h (x, v))) := by
          have hswap : BoundedMeasurable (fun q : (∀ j : Fin N, Ω j.succ) × Ω 0 => h (q.2, q.1)) :=
            hh.comp_measurable measurable_swap
          have heq : (fun v : ∀ j : Fin N, Ω j.succ => probVariance (μ 0) (fun x => h (x, v))) =
              fun v => (∫ x, (h (x, v)) ^ 2 ∂μ 0) - (∫ x, h (x, v) ∂μ 0) ^ 2 := by
            funext v
            exact probVariance_eq_sub_sq
              (hh.comp_measurable (measurable_id.prodMk measurable_const))
          rw [heq]
          exact hswap.sq.integral_prod_right.sub hswap.integral_prod_right.sq
        have hrhs : ∫ p : Ω 0 × (∀ j : Fin N, Ω j.succ),
            Γ₁ (fun x => h (x, p.2)) p.1 ∂((μ 0).prod (Measure.pi μ')) =
            ∫ v, probVariance (μ 0) (fun x => h (x, v)) ∂Measure.pi μ' := by
          rw [integral_prod_symm _ (hvar_bm.comp_measurable measurable_snd).integrable]
          simp
        rw [hrhs]
        simpa [Γ₁] using probVariance_integral_le hh
    rw [min_self] at hprod

    let e : (∀ i : Fin (N + 1), Ω i) ≃ᵐ Ω 0 × (∀ j : Fin N, Ω j.succ) :=
      MeasurableEquiv.piFinSuccAbove Ω 0
    have hmp : MeasurePreserving e (Measure.pi μ) ((μ 0).prod (Measure.pi μ')) :=
      measurePreserving_piFinSuccAbove μ 0
    refine ⟨zero_lt_one, fun f hf => ?_⟩
    let h : Ω 0 × (∀ j : Fin N, Ω j.succ) → ℝ := fun p => f (e.symm p)
    have hh : BoundedMeasurable h := hf.comp_measurable e.symm.measurable
    have hmean : ∫ x, f x ∂Measure.pi μ = ∫ p, h p ∂((μ 0).prod (Measure.pi μ')) := by
      rw [← hmp.integral_comp e.measurableEmbedding h]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp [h]
    have hvar_eq : probVariance (Measure.pi μ) f =
        probVariance ((μ 0).prod (Measure.pi μ')) h := by
      unfold probVariance
      rw [hmean, ← hmp.integral_comp e.measurableEmbedding
        (fun p => (h p - ∫ q, h q ∂((μ 0).prod (Measure.pi μ'))) ^ 2)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp [h]
    have he_symm0 : ∀ p : Ω 0 × (∀ j : Fin N, Ω j.succ), e.symm p 0 = p.1 := fun p => by
      have hp := congrArg Prod.fst (e.apply_symm_apply p)
      exact hp
    have he_symms : ∀ (p : Ω 0 × (∀ j : Fin N, Ω j.succ)) (j : Fin N),
        e.symm p j.succ = p.2 j := fun p j => by
      have hp := congrFun (congrArg Prod.snd (e.apply_symm_apply p)) j
      exact hp
    have hupd0 : ∀ (p : Ω 0 × (∀ j : Fin N, Ω j.succ)) (y : Ω 0),
        Function.update (e.symm p) 0 y = e.symm (y, p.2) := by
      intro p y
      funext k
      refine Fin.cases ?_ ?_ k
      · rw [Function.update_self, he_symm0]
      · intro j
        rw [Function.update_of_ne (Fin.succ_ne_zero j), he_symms, he_symms]
    have hupds : ∀ (p : Ω 0 × (∀ j : Fin N, Ω j.succ)) (j : Fin N) (y : Ω j.succ),
        Function.update (e.symm p) j.succ y = e.symm (p.1, Function.update p.2 j y) := by
      intro p j y
      funext k
      refine Fin.cases ?_ ?_ k
      · rw [Function.update_of_ne (Fin.succ_ne_zero j).symm, he_symm0, he_symm0]
      · intro l
        by_cases hlj : l = j
        · subst hlj
          rw [Function.update_self, he_symms]
          dsimp only
          rw [Function.update_self]
        · have hne : l.succ ≠ j.succ := fun h => hlj (Fin.succ_injective _ h)
          rw [Function.update_of_ne hne, he_symms, he_symms]
          dsimp only
          rw [Function.update_of_ne hlj]
    have hgamma_eq : ∀ p : Ω 0 × (∀ j : Fin N, Ω j.succ),
        glauberGamma μ f (e.symm p) =
          Γ₁ (fun x => h (x, p.2)) p.1 + glauberGamma μ' (fun y => h (p.1, y)) p.2 := by
      intro p
      unfold glauberGamma
      rw [Fin.sum_univ_succ]
      congr 1
      · simp only [Γ₁, h, hupd0]
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp only [μ', h, hupds]
    rw [hvar_eq]
    have hgamma_int' : ∫ p, (Γ₁ (fun x => h (x, p.2)) p.1 +
          glauberGamma μ' (fun y => h (p.1, y)) p.2) ∂((μ 0).prod (Measure.pi μ')) =
        ∫ x, glauberGamma μ f x ∂Measure.pi μ := by
      rw [← hmp.integral_comp e.measurableEmbedding
        (fun p => Γ₁ (fun x => h (x, p.2)) p.1 + glauberGamma μ' (fun y => h (p.1, y)) p.2)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [← hgamma_eq (e x), e.symm_apply_apply]
    rw [← hgamma_int']
    exact hprod.2 h hh

theorem hasTransferGap_iff_dirichlet {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : H →L[ℝ] H) (Ω : H) (Δ : ℝ) :
    HasTransferGap T Ω Δ ↔
      0 < Δ ∧
      ‖Ω‖ = 1 ∧
      T Ω = Ω ∧
      (∀ x y : H, inner ℝ (T x) y = inner ℝ x (T y)) ∧
      (∀ x : H, 0 ≤ inner ℝ x (T x)) ∧
      (∀ x : H, inner ℝ x (T x) ≤ ‖x‖ ^ 2) ∧
      ∀ ψ : H, inner ℝ ψ Ω = 0 →
        (1 - Real.exp (-Δ)) * ‖ψ‖ ^ 2 ≤ inner ℝ ψ (ψ - T ψ) := by
  unfold HasTransferGap
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  refine forall₂_congr fun ψ _ => ?_
  rw [inner_sub_right, real_inner_self_eq_norm_sq]
  constructor <;> intro h <;> linarith

private lemma osForm_shift_iter_symm (S : DiscreteOSSystem) (k : ℕ) (F G : S.Obs) :
    S.osForm (S.shift^[k] F) G = S.osForm F (S.shift^[k] G) := by
  induction k generalizing F G with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', ih, S.shift_symm]

private lemma osForm_shift_iter_nonneg_two_pow (S : DiscreteOSSystem) (F : S.Obs) :
    ∀ n : ℕ, 0 ≤ S.osForm F (S.shift^[2 ^ n] F)
  | 0 => by simpa using S.shift_nonneg F
  | n + 1 => by
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    rw [hpow, Function.iterate_add_apply, ← osForm_shift_iter_symm S (2 ^ n) F]
    exact S.osForm_nonneg _

private lemma osForm_shift_two_pow_bound (S : DiscreteOSSystem) (F : S.Obs) :
    ∀ n : ℕ,
      (S.osForm F (S.shift F)) ^ (2 ^ n) ≤
        (S.osForm F F) ^ (2 ^ n - 1) * S.osForm F (S.shift^[2 ^ n] F)
  | 0 => by simp
  | n + 1 => by
    have ih := osForm_shift_two_pow_bound S F n
    have hnn_lhs : 0 ≤ (S.osForm F (S.shift F)) ^ (2 ^ n) :=
      pow_nonneg (S.shift_nonneg F) _
    have hsq : ((S.osForm F (S.shift F)) ^ (2 ^ n)) ^ 2 ≤
        ((S.osForm F F) ^ (2 ^ n - 1) * S.osForm F (S.shift^[2 ^ n] F)) ^ 2 :=
      pow_le_pow_left₀ hnn_lhs ih 2
    have hcs : (S.osForm F (S.shift^[2 ^ n] F)) ^ 2 ≤
        S.osForm F F * S.osForm F (S.shift^[2 ^ (n + 1)] F) := by
      have h1 := S.osForm_cauchy_schwarz F (S.shift^[2 ^ n] F)
      have h2 : S.osForm (S.shift^[2 ^ n] F) (S.shift^[2 ^ n] F) =
          S.osForm F (S.shift^[2 ^ (n + 1)] F) := by
        rw [osForm_shift_iter_symm, ← Function.iterate_add_apply]
        congr 2; ring
      rwa [h2] at h1
    have hpow1 : 2 ^ (n + 1) = 2 ^ n * 2 := by ring
    have hexp : 2 * (2 ^ n - 1) + 1 = 2 ^ (n + 1) - 1 := by
      have hge : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      omega
    calc
      (S.osForm F (S.shift F)) ^ (2 ^ (n + 1))
          = ((S.osForm F (S.shift F)) ^ (2 ^ n)) ^ 2 := by rw [hpow1, pow_mul]
      _ ≤ ((S.osForm F F) ^ (2 ^ n - 1) * S.osForm F (S.shift^[2 ^ n] F)) ^ 2 := hsq
      _ = (S.osForm F F) ^ (2 * (2 ^ n - 1)) * (S.osForm F (S.shift^[2 ^ n] F)) ^ 2 := by
            rw [mul_pow, ← pow_mul, mul_comm (2 ^ n - 1) 2]
      _ ≤ (S.osForm F F) ^ (2 * (2 ^ n - 1)) *
            (S.osForm F F * S.osForm F (S.shift^[2 ^ (n + 1)] F)) :=
            mul_le_mul_of_nonneg_left hcs (pow_nonneg (S.osForm_nonneg F) _)
      _ = (S.osForm F F) ^ (2 ^ (n + 1) - 1) * S.osForm F (S.shift^[2 ^ (n + 1)] F) := by
            rw [← mul_assoc, ← pow_succ, hexp]

theorem hasTransferGap_of_exp_decay_const (S : DiscreteOSSystem) {Δ : ℝ} (hΔ : 0 < Δ)
    (hdec : ∀ F : S.Obs, S.osForm F S.vac = 0 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, S.osForm F (S.shift^[k] F) ≤ C * Real.exp (-Δ * (k : ℝ))) :
    HasTransferGap (osTransfer S) (osVac S) Δ := by
  have hbound_obs : ∀ F : S.Obs, S.osForm F S.vac = 0 →
      S.osForm F (S.shift F) ≤ Real.exp (-Δ) * S.osForm F F := by
    intro F hFvac
    rcases hdec F hFvac with ⟨C, hC, hCk⟩
    by_cases hF0 : S.osForm F F = 0
    · have hle := S.shift_le F
      rw [hF0] at hle ⊢
      linarith
    · have hFpos : 0 < S.osForm F F := lt_of_le_of_ne (S.osForm_nonneg F) (Ne.symm hF0)
      by_contra hgt
      push Not at hgt
      set r : ℝ := S.osForm F (S.shift F) / S.osForm F F
      have hr : Real.exp (-Δ) < r := (lt_div_iff₀ hFpos).mpr hgt
      set q : ℝ := r / Real.exp (-Δ)
      have hq1 : 1 < q := (one_lt_div (Real.exp_pos _)).mpr hr
      have hq_bound : ∀ n : ℕ, q ^ (2 ^ n) ≤ C / S.osForm F F := by
        intro n
        have hiter := osForm_shift_two_pow_bound S F n
        have hck := hCk (2 ^ n)
        have hpow_le : (S.osForm F (S.shift F)) ^ (2 ^ n) ≤
            (S.osForm F F) ^ (2 ^ n - 1) * (C * Real.exp (-Δ * ((2 ^ n : ℕ) : ℝ))) :=
          hiter.trans (mul_le_mul_of_nonneg_left hck (pow_nonneg hFpos.le _))
        have hexp_pow : Real.exp (-Δ * ((2 ^ n : ℕ) : ℝ)) = (Real.exp (-Δ)) ^ (2 ^ n) := by
          rw [mul_comm, Real.exp_natCast_mul]
        rw [hexp_pow] at hpow_le
        have h1 : r ^ (2 ^ n) ≤ (C / S.osForm F F) * (Real.exp (-Δ)) ^ (2 ^ n) := by
          rw [div_pow, div_le_iff₀ (pow_pos hFpos _)]
          have hexp_F : (S.osForm F F) ^ (2 ^ n - 1) * S.osForm F F = (S.osForm F F) ^ (2 ^ n) := by
            have hge : 1 ≤ 2 ^ n := Nat.one_le_two_pow
            rw [← pow_succ, Nat.sub_add_cancel hge]
          calc
            (S.osForm F (S.shift F)) ^ (2 ^ n)
                ≤ (S.osForm F F) ^ (2 ^ n - 1) * (C * (Real.exp (-Δ)) ^ (2 ^ n)) := hpow_le
            _ = (C / S.osForm F F) * (Real.exp (-Δ)) ^ (2 ^ n) * (S.osForm F F) ^ (2 ^ n) := by
                  rw [← hexp_F]
                  field_simp [hFpos.ne']
        rw [div_pow, div_le_iff₀ (pow_pos (Real.exp_pos _) _)]
        exact h1

      obtain ⟨n, hn⟩ := exists_nat_gt ((C / S.osForm F F) / (q - 1))
      have hbern : 1 + ((2 ^ n : ℕ) : ℝ) * (q - 1) ≤ q ^ (2 ^ n) := by
        have h := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ q - 1) (2 ^ n)
        simpa [add_sub_cancel] using h
      have hlt_pow : (n : ℝ) < ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self
      have hmul : C / S.osForm F F < ((2 ^ n : ℕ) : ℝ) * (q - 1) := by
        have h1 : (C / S.osForm F F) / (q - 1) < ((2 ^ n : ℕ) : ℝ) := hn.trans hlt_pow
        exact (div_lt_iff₀ (by linarith : 0 < q - 1)).mp h1
      linarith [hq_bound n]
  refine ⟨hΔ, osVac_norm S, osTransfer_vac S, osTransfer_symm S,
    osTransfer_nonneg S, osTransfer_le_one S, ?_⟩
  let P : OSHilbert S → OSHilbert S := fun x => x - inner ℝ x (osVac S) • osVac S
  have hP_cont : Continuous P := by fun_prop
  have hall : ∀ x : OSHilbert S,
      inner ℝ (P x) (osTransfer S (P x)) ≤ Real.exp (-Δ) * ‖P x‖ ^ 2 := by
    intro x
    refine UniformSpace.Completion.induction_on x
      (isClosed_le
        (Continuous.inner hP_cont ((osTransfer S).continuous.comp hP_cont))
        (continuous_const.mul ((continuous_norm.comp hP_cont).pow 2)))
      fun u => ?_
    obtain ⟨F, rfl⟩ := osQuot_surjective S u
    change inner ℝ (P (osEmbed S F)) (osTransfer S (P (osEmbed S F))) ≤
      Real.exp (-Δ) * ‖P (osEmbed S F)‖ ^ 2
    have hPF : P (osEmbed S F) = osEmbed S (osCenter S F) := by
      dsimp only [P]
      rw [osVac, osEmbed_inner, osCenter, map_sub, map_smul]
    have hcenter_vac : S.osForm (osCenter S F) S.vac = 0 := by
      unfold osCenter
      rw [psdBilin_sub_left S.osForm S.osForm_add_left S.osForm_smul_left,
        S.osForm_smul_left, S.osForm_vac, mul_one, sub_self]
    rw [hPF, osTransfer_embed, osEmbed_inner, osEmbed_norm_sq]
    exact hbound_obs (osCenter S F) hcenter_vac
  intro ψ hψ
  have hPψ : P ψ = ψ := by dsimp only [P]; rw [hψ, zero_smul, sub_zero]
  simpa only [hPψ] using hall ψ

end FunctionalInequalities

section SU2BesselAndRG

def su2BesselI (n : ℕ) (β : ℝ) : ℝ :=
  (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * Real.cos ((n : ℝ) * θ)

def su2WilsonRatio (β : ℝ) (m : ℕ) : ℝ :=
  wilsonCharCoeff β m / (((m : ℝ) + 1) * wilsonCharCoeff β 0)

theorem su2WilsonRatio_zero (β : ℝ) : su2WilsonRatio β 0 = 1 := by
  unfold su2WilsonRatio
  have h0 := (wilsonCharCoeff_zero_pos β).ne'
  simp [h0]

theorem su2BesselI_sub_eq_wilsonCharCoeff (m : ℕ) (β : ℝ) :
    su2BesselI m β - su2BesselI (m + 2) β = wilsonCharCoeff β m := by
  unfold su2BesselI wilsonCharCoeff su2WeylIntegral
  have hint1 : IntervalIntegrable
      (fun θ => Real.exp (β * Real.cos θ) * Real.cos ((m : ℝ) * θ)) volume 0 Real.pi :=
    ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 Real.pi
  have hint2 : IntervalIntegrable
      (fun θ => Real.exp (β * Real.cos θ) * Real.cos (((m + 2 : ℕ) : ℝ) * θ)) volume 0 Real.pi :=
    ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 Real.pi
  rw [← mul_sub, ← intervalIntegral.integral_sub hint1 hint2]
  have hpt : ∀ θ : ℝ,
      Real.exp (β * Real.cos θ) * Real.cos ((m : ℝ) * θ) -
        Real.exp (β * Real.cos θ) * Real.cos (((m + 2 : ℕ) : ℝ) * θ) =
      2 * ((Real.sin θ) ^ 2 * (Real.exp (β * Real.cos θ) * chebyshevU m (Real.cos θ))) := by
    intro θ
    have hU := chebyshevU_cos_mul_sin m θ
    have hcos_sub : Real.cos ((m : ℝ) * θ) =
        Real.cos (((m : ℝ) + 1) * θ) * Real.cos θ + Real.sin (((m : ℝ) + 1) * θ) * Real.sin θ := by
      rw [← Real.cos_sub]; congr 1; ring
    have hcos_add : Real.cos (((m + 2 : ℕ) : ℝ) * θ) =
        Real.cos (((m : ℝ) + 1) * θ) * Real.cos θ - Real.sin (((m : ℝ) + 1) * θ) * Real.sin θ := by
      rw [← Real.cos_add]; congr 1; push_cast; ring
    rw [hcos_sub, hcos_add]
    linear_combination -2 * Real.exp (β * Real.cos θ) * Real.sin θ * hU
  simp_rw [hpt, intervalIntegral.integral_const_mul]
  ring

theorem wilsonCharCoeff_eq_besselI {β : ℝ} (hβ : β ≠ 0) (m : ℕ) :
    wilsonCharCoeff β m = (2 * ((m : ℝ) + 1) / β) * su2BesselI (m + 1) β := by
  unfold wilsonCharCoeff su2WeylIntegral su2BesselI
  have hrewrite :
      (fun θ => (Real.sin θ) ^ 2 * (Real.exp (β * Real.cos θ) * chebyshevU m (Real.cos θ))) =
      fun θ => (Real.exp (β * Real.cos θ) * Real.sin θ) * Real.sin (((m : ℝ) + 1) * θ) := by
    funext θ
    have hU := chebyshevU_cos_mul_sin m θ
    linear_combination Real.exp (β * Real.cos θ) * Real.sin θ * hU
  rw [hrewrite]
  let u : ℝ → ℝ := fun θ => (-1 / β) * Real.exp (β * Real.cos θ)
  let u' : ℝ → ℝ := fun θ => Real.exp (β * Real.cos θ) * Real.sin θ
  let v : ℝ → ℝ := fun θ => Real.sin (((m : ℝ) + 1) * θ)
  let v' : ℝ → ℝ := fun θ => ((m : ℝ) + 1) * Real.cos (((m : ℝ) + 1) * θ)
  have hu : ∀ θ ∈ uIcc (0 : ℝ) Real.pi, HasDerivAt u (u' θ) θ := by
    intro θ _
    have h1 : HasDerivAt (fun t => β * Real.cos t) (β * (-Real.sin θ)) θ :=
      (Real.hasDerivAt_cos θ).const_mul β
    have h2 : HasDerivAt (fun t => Real.exp (β * Real.cos t))
        (Real.exp (β * Real.cos θ) * (β * (-Real.sin θ))) θ :=
      h1.exp
    have h3 := h2.const_mul (-1 / β)
    convert h3 using 1
    dsimp only [u']
    field_simp [hβ]
  have hv : ∀ θ ∈ uIcc (0 : ℝ) Real.pi, HasDerivAt v (v' θ) θ := by
    intro θ _
    have h1 : HasDerivAt (fun t => ((m : ℝ) + 1) * t) ((m : ℝ) + 1) θ := by
      simpa using (hasDerivAt_id θ).const_mul ((m : ℝ) + 1)
    have h2 := h1.sin
    convert h2 using 1
    ring
  have hu'_int : IntervalIntegrable u' volume 0 Real.pi :=
    ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul
      Real.continuous_sin).intervalIntegrable 0 Real.pi
  have hv'_int : IntervalIntegrable v' volume 0 Real.pi :=
    (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 Real.pi
  have hibp := intervalIntegral.integral_deriv_mul_eq_sub hu hv hu'_int hv'_int
  have hv0 : v 0 = 0 := by simp [v]
  have hvpi : v Real.pi = 0 := by
    dsimp only [v]
    have hcast : (((m : ℝ) + 1) * Real.pi) = (((m + 1 : ℕ) : ℝ) * Real.pi) := by push_cast; ring
    rw [hcast, Real.sin_nat_mul_pi]
  rw [hv0, hvpi, mul_zero, mul_zero, sub_zero] at hibp
  have hintA : IntervalIntegrable (fun θ => u' θ * v θ) volume 0 Real.pi :=
    hu'_int.mul_continuousOn
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
  have hintB : IntervalIntegrable (fun θ => u θ * v' θ) volume 0 Real.pi :=
    hv'_int.continuousOn_mul
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos))).continuousOn
  rw [intervalIntegral.integral_add hintA hintB] at hibp
  have hneg : ∫ θ in (0 : ℝ)..Real.pi, u' θ * v θ = -∫ θ in (0 : ℝ)..Real.pi, u θ * v' θ := by
    linarith
  have hB : (fun θ => u θ * v' θ) =
      fun θ => (-(((m : ℝ) + 1) / β)) *
        (Real.exp (β * Real.cos θ) * Real.cos (((m + 1 : ℕ) : ℝ) * θ)) := by
    funext θ
    dsimp only [u, v']
    push_cast
    ring
  rw [hneg, hB, intervalIntegral.integral_const_mul]
  ring

theorem su2BesselI_sub_eq_mul {β : ℝ} (hβ : β ≠ 0) (m : ℕ) :
    su2BesselI m β - su2BesselI (m + 2) β = (2 * ((m : ℝ) + 1) / β) * su2BesselI (m + 1) β := by
  rw [su2BesselI_sub_eq_wilsonCharCoeff, wilsonCharCoeff_eq_besselI hβ]

theorem su2BesselI_pos (n : ℕ) {β : ℝ} (hβ : 0 < β) : 0 < su2BesselI n β := by
  cases n with
  | zero =>
    unfold su2BesselI
    refine mul_pos (by positivity) ?_
    have hcont : ContinuousOn (fun θ => Real.exp (β * Real.cos θ) * Real.cos (((0 : ℕ) : ℝ) * θ))
        (Icc 0 Real.pi) :=
      ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).continuousOn
    refine intervalIntegral.integral_pos Real.pi_pos hcont ?_ ?_
    · intro θ _; simp [(Real.exp_pos _).le]
    · exact ⟨0, ⟨le_rfl, Real.pi_pos.le⟩, by simp [Real.exp_pos]⟩
  | succ m =>
    have hc := wilsonCharCoeff_pos hβ m
    rw [wilsonCharCoeff_eq_besselI hβ.ne' m] at hc
    have hfac : 0 < 2 * ((m : ℝ) + 1) / β := by positivity
    nlinarith

theorem su2WilsonRatio_eq_besselI_div {β : ℝ} (hβ : β ≠ 0) (m : ℕ) :
    su2WilsonRatio β m = su2BesselI (m + 1) β / su2BesselI 1 β := by
  unfold su2WilsonRatio
  rw [wilsonCharCoeff_eq_besselI hβ m, wilsonCharCoeff_eq_besselI hβ 0]
  have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
  simp only [Nat.cast_zero, zero_add]
  field_simp [hβ, hm]

theorem su2BesselI_at_zero (n : ℕ) :
    su2BesselI n 0 = if n = 0 then 1 else 0 := by
  unfold su2BesselI
  cases n with
  | zero =>
    simp [Real.pi_ne_zero]
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, zero_mul, Real.exp_zero, one_mul]
    have hkr : (((k + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    have hderiv : ∀ θ ∈ uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun t => Real.sin (((k + 1 : ℕ) : ℝ) * t) / ((k + 1 : ℕ) : ℝ))
          (Real.cos (((k + 1 : ℕ) : ℝ) * θ)) θ := by
      intro θ _
      have hd1 : HasDerivAt (fun t => ((k + 1 : ℕ) : ℝ) * t) ((k + 1 : ℕ) : ℝ) θ := by
        simpa using (hasDerivAt_id θ).const_mul ((k + 1 : ℕ) : ℝ)
      have hd2 := ((Real.hasDerivAt_sin (((k + 1 : ℕ) : ℝ) * θ)).comp θ hd1).div_const
        ((k + 1 : ℕ) : ℝ)
      rwa [mul_div_cancel_right₀ _ hkr] at hd2
    have hint : IntervalIntegrable (fun θ => Real.cos (((k + 1 : ℕ) : ℝ) * θ)) volume 0 Real.pi :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 Real.pi
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
      Real.sin_nat_mul_pi (k + 1)]
    simp

theorem su2BesselI_hasDerivAt_integral (n : ℕ) (β : ℝ) :
    HasDerivAt (su2BesselI n)
      ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
        Real.exp (β * Real.cos θ) * Real.cos θ * Real.cos ((n : ℝ) * θ)) β := by
  let F : ℝ → ℝ → ℝ := fun t θ => Real.exp (t * Real.cos θ) * Real.cos ((n : ℝ) * θ)
  let F' : ℝ → ℝ → ℝ := fun t θ => Real.exp (t * Real.cos θ) * Real.cos θ * Real.cos ((n : ℝ) * θ)
  let s : Set ℝ := Ioo (β - 1) (β + 1)
  have hs : s ∈ 𝓝 β := Ioo_mem_nhds (by linarith) (by linarith)
  have hF_meas : ∀ᶠ t in 𝓝 β, AEStronglyMeasurable (F t) (volume.restrict (uIoc 0 Real.pi)) :=
    Filter.Eventually.of_forall fun t =>
      ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  have hF_int : IntervalIntegrable (F β) volume 0 Real.pi :=
    ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 Real.pi
  have hF'_meas : AEStronglyMeasurable (F' β) (volume.restrict (uIoc 0 Real.pi)) :=
    (((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul Real.continuous_cos).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  have h_bound : ∀ᵐ θ ∂volume, θ ∈ uIoc 0 Real.pi → ∀ t ∈ s,
      ‖F' t θ‖ ≤ Real.exp (|β| + 1) := by
    refine ae_of_all _ fun θ _ t ht => ?_
    rw [Real.norm_eq_abs]
    dsimp only [F']
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have ht_abs : |t| ≤ |β| + 1 :=
      abs_le.mpr ⟨by linarith [ht.1, neg_abs_le β], by linarith [ht.2, le_abs_self β]⟩
    have hprod : t * Real.cos θ ≤ |β| + 1 := by
      calc
        t * Real.cos θ ≤ |t * Real.cos θ| := le_abs_self _
        _ = |t| * |Real.cos θ| := abs_mul _ _
        _ ≤ (|β| + 1) * 1 := mul_le_mul ht_abs (Real.abs_cos_le_one θ) (abs_nonneg _) (by positivity)
        _ = |β| + 1 := mul_one _
    calc
      Real.exp (t * Real.cos θ) * |Real.cos θ| * |Real.cos ((n : ℝ) * θ)|
          ≤ Real.exp (|β| + 1) * 1 * 1 := by
            refine mul_le_mul ?_ (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
            exact mul_le_mul (Real.exp_le_exp.mpr hprod) (Real.abs_cos_le_one _)
              (abs_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (|β| + 1) := by ring
  have h_diff : ∀ᵐ θ ∂volume, θ ∈ uIoc 0 Real.pi → ∀ t ∈ s,
      HasDerivAt (fun r => F r θ) (F' t θ) t := by
    refine ae_of_all _ fun θ _ t _ => ?_
    have h1 : HasDerivAt (fun r => r * Real.cos θ) (Real.cos θ) t := by
      simpa using (hasDerivAt_id t).mul_const (Real.cos θ)
    have h2 := h1.exp
    exact h2.mul_const (Real.cos ((n : ℝ) * θ))
  have hd := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs hF_meas hF_int hF'_meas h_bound (intervalIntegrable_const) h_diff).2
  exact hd.const_mul (1 / Real.pi)

theorem su2BesselI_hasDerivAt : ∀ (n : ℕ) (β : ℝ),
    HasDerivAt (su2BesselI n)
      (match n with
       | 0 => su2BesselI 1 β
       | k + 1 => (su2BesselI k β + su2BesselI (k + 2) β) / 2) β
  | 0, β => by
    have hd := su2BesselI_hasDerivAt_integral 0 β
    convert hd using 1
    dsimp only
    unfold su2BesselI
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => by simp
  | k + 1, β => by
    have hd := su2BesselI_hasDerivAt_integral (k + 1) β
    convert hd using 1
    dsimp only
    unfold su2BesselI
    have hint1 : IntervalIntegrable
        (fun θ => Real.exp (β * Real.cos θ) * Real.cos ((k : ℝ) * θ)) volume 0 Real.pi :=
      ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 Real.pi
    have hint2 : IntervalIntegrable
        (fun θ => Real.exp (β * Real.cos θ) * Real.cos (((k + 2 : ℕ) : ℝ) * θ)) volume 0 Real.pi :=
      ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 Real.pi
    have hsum :
        (((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * Real.cos ((k : ℝ) * θ)) +
         ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * Real.cos (((k + 2 : ℕ) : ℝ) * θ))) / 2 =
        (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
          ((Real.exp (β * Real.cos θ) * Real.cos ((k : ℝ) * θ) +
            Real.exp (β * Real.cos θ) * Real.cos (((k + 2 : ℕ) : ℝ) * θ)) / 2) := by
      rw [← mul_add, ← intervalIntegral.integral_add hint1 hint2,
        intervalIntegral.integral_div]
      ring
    rw [hsum]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hcos_sub : Real.cos ((k : ℝ) * θ) =
        Real.cos (((k + 1 : ℕ) : ℝ) * θ) * Real.cos θ +
          Real.sin (((k + 1 : ℕ) : ℝ) * θ) * Real.sin θ := by
      rw [← Real.cos_sub]; congr 1; push_cast; ring
    have hcos_add : Real.cos (((k + 2 : ℕ) : ℝ) * θ) =
        Real.cos (((k + 1 : ℕ) : ℝ) * θ) * Real.cos θ -
          Real.sin (((k + 1 : ℕ) : ℝ) * θ) * Real.sin θ := by
      rw [← Real.cos_add]; congr 1; push_cast; ring
    rw [hcos_sub, hcos_add]
    ring

theorem su2BesselI_diff_exp_hasDerivAt (n : ℕ) {β : ℝ} (hβ : β ≠ 0) :
    HasDerivAt (fun t => Real.exp t * (su2BesselI n t - su2BesselI (n + 1) t))
      (Real.exp β * (((n : ℝ) / β) * su2BesselI n β + (((n : ℝ) + 1) / β) * su2BesselI (n + 1) β))
      β := by
  have hd_n : HasDerivAt (su2BesselI n) (su2BesselI (n + 1) β + ((n : ℝ) / β) * su2BesselI n β) β := by
    cases n with
    | zero =>
      simpa using su2BesselI_hasDerivAt 0 β
    | succ k =>
      have h := su2BesselI_hasDerivAt (k + 1) β
      dsimp only at h
      have hrec := su2BesselI_sub_eq_mul hβ k
      convert h using 1
      have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      linear_combination -(1 / 2 : ℝ) * hrec
  have hd_succ : HasDerivAt (su2BesselI (n + 1))
      (su2BesselI n β - (((n : ℝ) + 1) / β) * su2BesselI (n + 1) β) β := by
    have h := su2BesselI_hasDerivAt (n + 1) β
    dsimp only at h
    have hrec := su2BesselI_sub_eq_mul hβ n
    convert h using 1
    linear_combination (1 / 2 : ℝ) * hrec
  have hd := (Real.hasDerivAt_exp β).fun_mul (hd_n.fun_sub hd_succ)
  convert hd using 1
  ring

theorem su2BesselI_succ_lt (n : ℕ) {β : ℝ} (hβ : 0 < β) :
    su2BesselI (n + 1) β < su2BesselI n β := by
  let g : ℝ → ℝ := fun t => Real.exp t * (su2BesselI n t - su2BesselI (n + 1) t)
  have hg_cont : Continuous g := by
    refine Real.continuous_exp.mul ?_
    exact (continuous_iff_continuousAt.mpr fun t => (su2BesselI_hasDerivAt n t).continuousAt).sub
      (continuous_iff_continuousAt.mpr fun t => (su2BesselI_hasDerivAt (n + 1) t).continuousAt)
  have hg_mono : StrictMonoOn g (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hg_cont.continuousOn fun t ht => ?_
    have ht_pos : 0 < t := by simpa [interior_Ici] using ht
    rw [(su2BesselI_diff_exp_hasDerivAt n ht_pos.ne').deriv]
    have hIn := su2BesselI_pos n ht_pos
    have hIn1 := su2BesselI_pos (n + 1) ht_pos
    have h1 : 0 ≤ ((n : ℝ) / t) * su2BesselI n t := by positivity
    have h2 : 0 < (((n : ℝ) + 1) / t) * su2BesselI (n + 1) t := by positivity
    exact mul_pos (Real.exp_pos t) (by linarith)
  have hg0 : 0 ≤ g 0 := by
    dsimp only [g]
    rw [Real.exp_zero, one_mul, su2BesselI_at_zero n, su2BesselI_at_zero (n + 1)]
    simp only [Nat.succ_ne_zero, ↓reduceIte, sub_zero]
    split_ifs <;> norm_num
  have hlt : g 0 < g β := hg_mono (Set.mem_Ici.mpr le_rfl) hβ.le hβ
  have hpos : 0 < Real.exp β * (su2BesselI n β - su2BesselI (n + 1) β) := hg0.trans_lt hlt
  have hdiff : 0 < su2BesselI n β - su2BesselI (n + 1) β := by
    nlinarith [Real.exp_pos β]
  linarith

theorem su2BesselI_strictAnti {β : ℝ} (hβ : 0 < β) : StrictAnti (fun n : ℕ => su2BesselI n β) :=
  strictAnti_nat_of_succ_lt fun n => su2BesselI_succ_lt n hβ

theorem su2WilsonRatio_strictAnti {β : ℝ} (hβ : 0 < β) : StrictAnti (su2WilsonRatio β) := by
  intro a b hab
  rw [su2WilsonRatio_eq_besselI_div hβ.ne' a, su2WilsonRatio_eq_besselI_div hβ.ne' b]
  exact div_lt_div_of_pos_right (su2BesselI_strictAnti hβ (Nat.succ_lt_succ hab))
    (su2BesselI_pos 1 hβ)

theorem su2WilsonRatio_pos {β : ℝ} (hβ : 0 < β) (m : ℕ) : 0 < su2WilsonRatio β m := by
  rw [su2WilsonRatio_eq_besselI_div hβ.ne' m]
  exact div_pos (su2BesselI_pos (m + 1) hβ) (su2BesselI_pos 1 hβ)

theorem su2WilsonRatio_le_one_of_pos {β : ℝ} (hβ : 0 < β) (m : ℕ) : su2WilsonRatio β m ≤ 1 := by
  rw [← su2WilsonRatio_zero β]
  exact (su2WilsonRatio_strictAnti hβ).antitone (Nat.zero_le m)

theorem su2WilsonRatio_le_fund {β : ℝ} (hβ : 0 < β) {m : ℕ} (hm : 1 ≤ m) :
    su2WilsonRatio β m ≤ su2WilsonRatio β 1 :=
  (su2WilsonRatio_strictAnti hβ).antitone hm

theorem su2WilsonRatio_fund_lt_one {β : ℝ} (hβ : 0 < β) : su2WilsonRatio β 1 < 1 := by
  rw [← su2WilsonRatio_zero β]
  exact su2WilsonRatio_strictAnti hβ zero_lt_one

theorem su2BesselI_second_fluctuation {β : ℝ} (hβ : β ≠ 0) :
    2 * (su2BesselI 0 β - su2BesselI 1 β) - (1 / β) * su2BesselI 1 β =
      (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
        Real.exp (β * Real.cos θ) * (1 - Real.cos θ) ^ 2 := by
  have hrec := su2BesselI_sub_eq_mul hβ 0
  have hstep : 2 * (su2BesselI 0 β - su2BesselI 1 β) - (1 / β) * su2BesselI 1 β =
      (3 / 2 : ℝ) * su2BesselI 0 β - 2 * su2BesselI 1 β + (1 / 2 : ℝ) * su2BesselI 2 β := by
    simp only [Nat.cast_zero, zero_add] at hrec
    linear_combination (1 / 2 : ℝ) * hrec
  rw [hstep]
  unfold su2BesselI
  have hint : ∀ k : ℕ, IntervalIntegrable
      (fun θ => Real.exp (β * Real.cos θ) * Real.cos ((k : ℝ) * θ)) volume 0 Real.pi := fun k =>
    ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 Real.pi
  have hcomb :
      (3 / 2 : ℝ) * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * Real.cos (((0 : ℕ) : ℝ) * θ)) -
      2 * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * Real.cos (((1 : ℕ) : ℝ) * θ)) +
      (1 / 2 : ℝ) * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * Real.cos (((2 : ℕ) : ℝ) * θ)) =
      (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
        ((3 / 2 : ℝ) * (Real.exp (β * Real.cos θ) * Real.cos (((0 : ℕ) : ℝ) * θ)) -
         2 * (Real.exp (β * Real.cos θ) * Real.cos (((1 : ℕ) : ℝ) * θ)) +
         (1 / 2 : ℝ) * (Real.exp (β * Real.cos θ) * Real.cos (((2 : ℕ) : ℝ) * θ))) := by
    rw [intervalIntegral.integral_add
          ((hint 0).const_mul _ |>.sub ((hint 1).const_mul _))
          ((hint 2).const_mul _),
      intervalIntegral.integral_sub ((hint 0).const_mul _) ((hint 1).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    ring
  rw [hcomb]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hcos2 : Real.cos (2 * θ) = 2 * (Real.cos θ) ^ 2 - 1 := Real.cos_two_mul θ
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, Real.cos_zero, mul_one,
    one_mul, hcos2]
  ring

private lemma sin_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  let f : ℝ → ℝ := fun t => t - Real.sin t
  have hf_cont : Continuous f := continuous_id.sub Real.continuous_sin
  have hf_mono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hf_cont.continuousOn
      (fun t _ => ((hasDerivAt_id t).sub (Real.hasDerivAt_sin t)).differentiableAt.differentiableWithinAt)
      fun t _ => ?_
    have hd : HasDerivAt f (1 - Real.cos t) t := (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)
    rw [hd.deriv]
    linarith [Real.cos_le_one t]
  have hle : f 0 ≤ f x := hf_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp only [f, Real.sin_zero, sub_zero] at hle
  linarith

private lemma su2BesselI_one_lower_bound {ε : ℝ} (hε : 0 < ε) {β : ℝ} (hβ : 0 < β) :
    let δ : ℝ := min (Real.pi / 4) (Real.sqrt (ε / 4))
    (β / Real.pi) * (δ * (Real.sin δ) ^ 2 * Real.exp (β * (1 - ε / 2))) ≤ su2BesselI 1 β := by
  intro δ
  have hδ_pos : 0 < δ := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
  have hδ_pi4 : δ ≤ Real.pi / 4 := min_le_left _ _
  have hδ_sq : δ ^ 2 ≤ ε / 4 := by
    have hle : δ ≤ Real.sqrt (ε / 4) := min_le_right _ _
    have hsq := pow_le_pow_left₀ hδ_pos.le hle 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have h2δ_le_pi2 : 2 * δ ≤ Real.pi / 2 := by linarith
  have h2δ_le_pi : 2 * δ ≤ Real.pi := by linarith [Real.pi_pos]
  have hI1 : su2BesselI 1 β =
      (β / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ 2 * Real.exp (β * Real.cos θ) := by
    have hc := wilsonCharCoeff_eq_besselI hβ.ne' 0
    have hdef : wilsonCharCoeff β 0 =
        (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ 2 * Real.exp (β * Real.cos θ) := by
      unfold wilsonCharCoeff su2WeylIntegral
      congr 1
      refine intervalIntegral.integral_congr fun θ _ => by simp [chebyshevU]
    rw [hdef] at hc
    simp only [Nat.cast_zero, zero_add] at hc
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hβ.ne', hpi] at hc ⊢
    linarith
  rw [hI1]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let g : ℝ → ℝ := fun θ => (Real.sin θ) ^ 2 * Real.exp (β * Real.cos θ)
  have hg_cont : Continuous g :=
    (Real.continuous_sin.pow 2).mul (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos))
  have hg_nn : ∀ θ, 0 ≤ g θ := fun θ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hsplit1 : ∫ θ in (0 : ℝ)..Real.pi, g θ =
      (∫ θ in (0 : ℝ)..δ, g θ) + (∫ θ in δ..(2 * δ), g θ) + (∫ θ in (2 * δ)..Real.pi, g θ) := by
    have h12 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) 0 δ)
      (hg_cont.intervalIntegrable (μ := volume) δ (2 * δ))
    have h23 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) 0 (2 * δ))
      (hg_cont.intervalIntegrable (μ := volume) (2 * δ) Real.pi)
    linarith
  have hpart1 : 0 ≤ ∫ θ in (0 : ℝ)..δ, g θ :=
    intervalIntegral.integral_nonneg hδ_pos.le fun θ _ => hg_nn θ
  have hpart3 : 0 ≤ ∫ θ in (2 * δ)..Real.pi, g θ :=
    intervalIntegral.integral_nonneg h2δ_le_pi fun θ _ => hg_nn θ
  have hmid : δ * (Real.sin δ) ^ 2 * Real.exp (β * (1 - ε / 2)) ≤ ∫ θ in δ..(2 * δ), g θ := by
    have hconst : ∫ _θ in δ..(2 * δ), ((Real.sin δ) ^ 2 * Real.exp (β * (1 - ε / 2))) =
        δ * (Real.sin δ) ^ 2 * Real.exp (β * (1 - ε / 2)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [← hconst]
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (hg_cont.intervalIntegrable δ (2 * δ)) fun θ hθ => ?_
    have hsin_le : Real.sin δ ≤ Real.sin θ :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith⟩
        ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩ hθ.1
    have hsin_nn : 0 ≤ Real.sin δ :=
      (Real.sin_pos_of_pos_of_lt_pi hδ_pos (by linarith [Real.pi_pos])).le
    have hcos_ge : Real.cos (2 * δ) ≤ Real.cos θ :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        ⟨by linarith, by linarith⟩ hθ.2
    have hcos_lb : 1 - ε / 2 ≤ Real.cos (2 * δ) := by
      have h2 := Real.cos_two_mul' δ
      have hsin_le_δ : Real.sin δ ≤ δ := sin_le_self_of_nonneg hδ_pos.le
      have hsin_sq : (Real.sin δ) ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ hsin_nn hsin_le_δ 2
      have hsc := Real.sin_sq_add_cos_sq δ
      nlinarith
    exact mul_le_mul (pow_le_pow_left₀ hsin_nn hsin_le 2)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hcos_lb.trans hcos_ge) hβ.le))
      (Real.exp_pos _).le (sq_nonneg _)
  linarith

theorem su2BesselI_zero_sub_one_asymptotic :
    Tendsto (fun β => β * (su2BesselI 0 β - su2BesselI 1 β) / su2BesselI 1 β) atTop (nhds (1 / 2)) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  set ε : ℝ := min (1 / 2) (η / 2)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_le_η2 : ε ≤ η / 2 := min_le_right _ _
  set δ : ℝ := min (Real.pi / 4) (Real.sqrt (ε / 4))
  have hδ_pos : 0 < δ := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
  have hδ_lt_pi : δ < Real.pi := by
    have : δ ≤ Real.pi / 4 := min_le_left _ _
    linarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ_pos hδ_lt_pi
  set K : ℝ := (1 / (2 - ε)) * (4 * Real.pi / (δ * (Real.sin δ) ^ 2))
  have hK_pos : 0 < K := by
    have h2e : 0 < 2 - ε := by linarith
    positivity
  have hexp_zero : Tendsto (fun β : ℝ => K * Real.exp (-(ε / 2) * β)) atTop (nhds 0) := by
    have h1 : Tendsto (fun β : ℝ => -(ε / 2) * β) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith : -(ε / 2) < 0) tendsto_id
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp h1).const_mul K
  rw [Metric.tendsto_atTop] at hexp_zero
  obtain ⟨B₀, hB₀⟩ := hexp_zero (η / 2) (by positivity)
  refine ⟨max B₀ 1, fun β hβ => ?_⟩
  have hβ_pos : 0 < β := by linarith [le_max_right B₀ 1]
  have hβ_ge : B₀ ≤ β := (le_max_left B₀ 1).trans hβ
  have hI1_pos : 0 < su2BesselI 1 β := su2BesselI_pos 1 hβ_pos
  have hfluct := su2BesselI_second_fluctuation hβ_pos.ne'

  have hfluct_nn : 0 ≤ (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
      Real.exp (β * Real.cos θ) * (1 - Real.cos θ) ^ 2 :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg Real.pi_pos.le fun θ _ =>
      mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  have hlo : 1 / 2 ≤ β * (su2BesselI 0 β - su2BesselI 1 β) / su2BesselI 1 β := by
    rw [le_div_iff₀ hI1_pos]
    have h1 : (1 / β) * su2BesselI 1 β ≤ 2 * (su2BesselI 0 β - su2BesselI 1 β) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hβ_pos.le
    have hmul : β * ((1 / β) * su2BesselI 1 β) = su2BesselI 1 β := by field_simp [hβ_pos.ne']
    linarith

  have hpt_ub : ∀ θ ∈ uIcc (0 : ℝ) Real.pi,
      Real.exp (β * Real.cos θ) * (1 - Real.cos θ) ^ 2 ≤
        ε * (Real.exp (β * Real.cos θ) * (1 - Real.cos θ)) + 4 * Real.exp (β * (1 - ε)) := by
    intro θ _
    set u : ℝ := 1 - Real.cos θ
    have hu_nn : 0 ≤ u := by linarith [Real.cos_le_one θ]
    have hu_le2 : u ≤ 2 := by linarith [Real.neg_one_le_cos θ]
    by_cases hu : u ≤ ε
    · have h1 : Real.exp (β * Real.cos θ) * u ^ 2 ≤ ε * (Real.exp (β * Real.cos θ) * u) := by
        have hu2 : u ^ 2 ≤ ε * u := by nlinarith
        nlinarith [Real.exp_pos (β * Real.cos θ)]
      linarith [Real.exp_pos (β * (1 - ε))]
    · push Not at hu
      have hcos_lt : Real.cos θ ≤ 1 - ε := by linarith
      have hexp_le : Real.exp (β * Real.cos θ) ≤ Real.exp (β * (1 - ε)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hcos_lt hβ_pos.le)
      have hu2 : u ^ 2 ≤ 4 := by nlinarith
      have h1 : Real.exp (β * Real.cos θ) * u ^ 2 ≤ 4 * Real.exp (β * (1 - ε)) := by
        nlinarith [Real.exp_pos (β * Real.cos θ), Real.exp_pos (β * (1 - ε))]
      have h2 : 0 ≤ ε * (Real.exp (β * Real.cos θ) * u) := by positivity
      linarith
  have hint_lhs : IntervalIntegrable
      (fun θ => Real.exp (β * Real.cos θ) * (1 - Real.cos θ) ^ 2) volume 0 Real.pi :=
    ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul
      ((continuous_const.sub Real.continuous_cos).pow 2)).intervalIntegrable 0 Real.pi
  have hint_rhs1 : IntervalIntegrable
      (fun θ => ε * (Real.exp (β * Real.cos θ) * (1 - Real.cos θ))) volume 0 Real.pi :=
    (continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul
      (continuous_const.sub Real.continuous_cos))).intervalIntegrable 0 Real.pi
  have hint_sub : (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
      Real.exp (β * Real.cos θ) * (1 - Real.cos θ) = su2BesselI 0 β - su2BesselI 1 β := by
    unfold su2BesselI
    have h0 : IntervalIntegrable
        (fun θ => Real.exp (β * Real.cos θ) * Real.cos ((0 : ℝ) * θ)) volume 0 Real.pi :=
      ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 Real.pi
    have h1 : IntervalIntegrable
        (fun θ => Real.exp (β * Real.cos θ) * Real.cos ((1 : ℝ) * θ)) volume 0 Real.pi :=
      ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 Real.pi
    simp only [Nat.cast_zero, Nat.cast_one]
    rw [← mul_sub, ← intervalIntegral.integral_sub h0 h1]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => by simp; ring
  have hub_int :
      (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * (1 - Real.cos θ) ^ 2 ≤
        ε * (su2BesselI 0 β - su2BesselI 1 β) + 4 * Real.exp (β * (1 - ε)) := by
    have hmono := intervalIntegral.integral_mono_on Real.pi_pos.le hint_lhs
      (hint_rhs1.add intervalIntegrable_const) (fun θ hθ => hpt_ub θ (uIcc_of_le Real.pi_pos.le ▸ hθ))
    rw [intervalIntegral.integral_add hint_rhs1 intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono (by positivity : (0 : ℝ) ≤ 1 / Real.pi)
    have hrhs_eq : (1 / Real.pi) *
        ((ε * ∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * (1 - Real.cos θ)) +
          Real.pi * (4 * Real.exp (β * (1 - ε)))) =
        ε * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * (1 - Real.cos θ)) +
          4 * Real.exp (β * (1 - ε)) := by
      have hpi := Real.pi_ne_zero
      field_simp [hpi]
    rw [hrhs_eq, hint_sub] at hmul
    exact hmul
  have h2e_pos : 0 < 2 - ε := by linarith
  have hstep_ub : (2 - ε) * (β * (su2BesselI 0 β - su2BesselI 1 β)) ≤
      su2BesselI 1 β + 4 * β * Real.exp (β * (1 - ε)) := by
    have h1 : (2 - ε) * (su2BesselI 0 β - su2BesselI 1 β) ≤
        (1 / β) * su2BesselI 1 β + 4 * Real.exp (β * (1 - ε)) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hβ_pos.le
    have hcancel : β * ((1 / β) * su2BesselI 1 β) = su2BesselI 1 β := by field_simp [hβ_pos.ne']
    linarith
  have hI1_lb := su2BesselI_one_lower_bound hε_pos hβ_pos
  have hexp_ratio : 4 * β * Real.exp (β * (1 - ε)) / su2BesselI 1 β ≤
      (4 * Real.pi / (δ * (Real.sin δ) ^ 2)) * Real.exp (-(ε / 2) * β) := by
    have hden_pos : 0 < (β / Real.pi) * (δ * (Real.sin δ) ^ 2 * Real.exp (β * (1 - ε / 2))) := by
      positivity
    have h1 : 4 * β * Real.exp (β * (1 - ε)) / su2BesselI 1 β ≤
        4 * β * Real.exp (β * (1 - ε)) /
          ((β / Real.pi) * (δ * (Real.sin δ) ^ 2 * Real.exp (β * (1 - ε / 2)))) :=
      div_le_div_of_nonneg_left (by positivity) hden_pos hI1_lb
    have hexp_eq : Real.exp (β * (1 - ε)) / Real.exp (β * (1 - ε / 2)) =
        Real.exp (-(ε / 2) * β) := by
      rw [← Real.exp_sub]; congr 1; ring
    have h2 : 4 * β * Real.exp (β * (1 - ε)) /
          ((β / Real.pi) * (δ * (Real.sin δ) ^ 2 * Real.exp (β * (1 - ε / 2)))) =
        (4 * Real.pi / (δ * (Real.sin δ) ^ 2)) * Real.exp (-(ε / 2) * β) := by
      rw [← hexp_eq]
      have hpi := Real.pi_ne_zero
      have hsin_ne : (Real.sin δ) ^ 2 ≠ 0 := (sq_pos_of_pos hsin_pos).ne'
      have hexp_ne : Real.exp (β * (1 - ε / 2)) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hβ_pos.ne', hpi, hδ_pos.ne', hsin_ne, hexp_ne]
    linarith
  have hub : β * (su2BesselI 0 β - su2BesselI 1 β) / su2BesselI 1 β ≤
      1 / (2 - ε) + K * Real.exp (-(ε / 2) * β) := by
    have h1 := div_le_div_of_nonneg_right hstep_ub (mul_pos h2e_pos hI1_pos).le
    have hEqL : (2 - ε) * (β * (su2BesselI 0 β - su2BesselI 1 β)) / ((2 - ε) * su2BesselI 1 β) =
        β * (su2BesselI 0 β - su2BesselI 1 β) / su2BesselI 1 β := by
      field_simp [h2e_pos.ne', hI1_pos.ne']
    have hEqR : (su2BesselI 1 β + 4 * β * Real.exp (β * (1 - ε))) / ((2 - ε) * su2BesselI 1 β) =
        1 / (2 - ε) + (1 / (2 - ε)) * (4 * β * Real.exp (β * (1 - ε)) / su2BesselI 1 β) := by
      field_simp [h2e_pos.ne', hI1_pos.ne']
    rw [hEqL, hEqR] at h1
    have h2 := mul_le_mul_of_nonneg_left hexp_ratio (by positivity : (0 : ℝ) ≤ 1 / (2 - ε))
    dsimp only [K]
    linarith
  have h12 : 1 / (2 - ε) - 1 / 2 ≤ η / 4 := by
    have hdiff : 1 / (2 - ε) - 1 / 2 = ε / (2 * (2 - ε)) := by
      field_simp [h2e_pos.ne']; ring
    rw [hdiff, div_le_iff₀ (by linarith : 0 < 2 * (2 - ε))]
    nlinarith
  have htail : K * Real.exp (-(ε / 2) * β) < η / 2 := by
    have h := hB₀ β hβ_ge
    rw [Real.dist_eq, sub_zero, abs_of_pos (mul_pos hK_pos (Real.exp_pos _))] at h
    exact h
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]
  linarith

private lemma su2BesselI_div_one_tendsto_one :
    ∀ n : ℕ, Tendsto (fun β => su2BesselI n β / su2BesselI 1 β) atTop (nhds 1)
  | 0 => by
    have h1 : Tendsto (fun β => (1 / β) * (β * (su2BesselI 0 β - su2BesselI 1 β) / su2BesselI 1 β))
        atTop (nhds (0 * (1 / 2))) :=
      (tendsto_const_nhds.div_atTop tendsto_id).mul su2BesselI_zero_sub_one_asymptotic
    rw [zero_mul] at h1
    have h2 : Tendsto (fun β => 1 + (1 / β) * (β * (su2BesselI 0 β - su2BesselI 1 β) / su2BesselI 1 β))
        atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add h1
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    have hI1 := (su2BesselI_pos 1 hβ).ne'
    field_simp [hβ.ne', hI1]
    ring
  | 1 => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    exact (div_self (su2BesselI_pos 1 hβ).ne').symm
  | k + 2 => by
    have ih0 := su2BesselI_div_one_tendsto_one k
    have ih1 := su2BesselI_div_one_tendsto_one (k + 1)
    have hzero : Tendsto (fun β => (2 * ((k : ℝ) + 1) / β) * (su2BesselI (k + 1) β / su2BesselI 1 β))
        atTop (nhds (0 * 1)) :=
      (tendsto_const_nhds.div_atTop tendsto_id).mul ih1
    rw [zero_mul] at hzero
    have hsub : Tendsto (fun β => su2BesselI k β / su2BesselI 1 β -
        (2 * ((k : ℝ) + 1) / β) * (su2BesselI (k + 1) β / su2BesselI 1 β)) atTop (nhds (1 - 0)) :=
      ih0.sub hzero
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    have hrec := su2BesselI_sub_eq_mul hβ.ne' k
    have hI1 := (su2BesselI_pos 1 hβ).ne'
    have hmul : β * (su2BesselI k β - su2BesselI (k + 2) β) =
        2 * ((k : ℝ) + 1) * su2BesselI (k + 1) β := by
      rw [hrec]; field_simp [hβ.ne']
    field_simp [hI1, hβ.ne']
    linarith

theorem su2WilsonRatio_tendsto_one (m : ℕ) :
    Tendsto (fun β => su2WilsonRatio β m) atTop (nhds 1) := by
  refine (su2BesselI_div_one_tendsto_one (m + 1)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  exact (su2WilsonRatio_eq_besselI_div hβ.ne' m).symm

private lemma su2BesselI_step_diff_asymptotic :
    ∀ n : ℕ,
      Tendsto (fun β => β * (su2BesselI n β - su2BesselI (n + 1) β) / su2BesselI 1 β)
        atTop (nhds ((n : ℝ) + 1 / 2))
  | 0 => by simpa using su2BesselI_zero_sub_one_asymptotic
  | n + 1 => by
    have ih := su2BesselI_step_diff_asymptotic n
    have hrat := su2BesselI_div_one_tendsto_one (n + 1)
    have hlim : Tendsto (fun β =>
        (2 * ((n : ℝ) + 1)) * (su2BesselI (n + 1) β / su2BesselI 1 β) -
          β * (su2BesselI n β - su2BesselI (n + 1) β) / su2BesselI 1 β)
        atTop (nhds ((2 * ((n : ℝ) + 1)) * 1 - ((n : ℝ) + 1 / 2))) :=
      (hrat.const_mul (2 * ((n : ℝ) + 1))).sub ih
    have hval : (2 * ((n : ℝ) + 1)) * 1 - ((n : ℝ) + 1 / 2) = (((n + 1 : ℕ) : ℝ) + 1 / 2) := by
      push_cast; ring
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    have hrec := su2BesselI_sub_eq_mul hβ.ne' n
    have hI1 := (su2BesselI_pos 1 hβ).ne'
    have hmul : β * (su2BesselI n β - su2BesselI (n + 2) β) =
        2 * ((n : ℝ) + 1) * su2BesselI (n + 1) β := by
      rw [hrec]; field_simp [hβ.ne']
    field_simp [hI1]
    linarith

theorem su2WilsonRatio_asymptotic :
    ∀ m : ℕ, Tendsto (fun β => β * (1 - su2WilsonRatio β m)) atTop (nhds (2 * su2Casimir m))
  | 0 => by
    simp only [su2WilsonRatio_zero, sub_self, mul_zero, su2Casimir_zero]
    exact tendsto_const_nhds
  | m + 1 => by
    have ih := su2WilsonRatio_asymptotic m
    have hstep := su2BesselI_step_diff_asymptotic (m + 1)
    have hlim := ih.add hstep
    have hcas : 2 * su2Casimir m + (((m + 1 : ℕ) : ℝ) + 1 / 2) = 2 * su2Casimir (m + 1) := by
      unfold su2Casimir; push_cast; ring
    rw [hcas] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    rw [su2WilsonRatio_eq_besselI_div hβ.ne' m, su2WilsonRatio_eq_besselI_div hβ.ne' (m + 1)]
    have hI1 := (su2BesselI_pos 1 hβ).ne'
    field_simp [hI1]
    ring

theorem su2WilsonRatio_log_asymptotic (m : ℕ) :
    Tendsto (fun β => β * (-Real.log (su2WilsonRatio β m))) atTop (nhds (2 * su2Casimir m)) := by
  cases m with
  | zero =>
    simp only [su2WilsonRatio_zero, Real.log_one, neg_zero, mul_zero, su2Casimir_zero]
    exact tendsto_const_nhds
  | succ k =>
    have hderiv : HasDerivAt Real.log 1 1 := by
      simpa using Real.hasDerivAt_log one_ne_zero
    have hslope : Tendsto (fun u : ℝ => -Real.log u / (1 - u)) (𝓝[≠] 1) (nhds 1) := by
      have h1 : Tendsto (slope Real.log 1) (𝓝[≠] 1) (nhds 1) :=
        hasDerivAt_iff_tendsto_slope.mp hderiv
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      have hne : u - 1 ≠ 0 := sub_ne_zero.mpr hu
      have hne' : 1 - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu)
      simp only [slope_def_field, Real.log_one, sub_zero]
      field_simp [hne, hne']
      ring
    have hrat_ne : Tendsto (fun β => su2WilsonRatio β (k + 1)) atTop (𝓝[≠] 1) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (su2WilsonRatio_tendsto_one (k + 1)) ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
      exact ne_of_lt ((su2WilsonRatio_le_fund hβ (Nat.succ_pos k)).trans_lt
        (su2WilsonRatio_fund_lt_one hβ))
    have hcomp := hslope.comp hrat_ne
    have hprod := (su2WilsonRatio_asymptotic (k + 1)).mul hcomp
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    have hlt : su2WilsonRatio β (k + 1) < 1 :=
      (su2WilsonRatio_le_fund hβ (Nat.succ_pos k)).trans_lt (su2WilsonRatio_fund_lt_one hβ)
    have hne : 1 - su2WilsonRatio β (k + 1) ≠ 0 := by linarith
    dsimp only [Function.comp_apply]
    field_simp [hne]

def diagShift (w : ℕ → ℝ) : (ℕ →₀ ℝ) →ₗ[ℝ] (ℕ →₀ ℝ) where
  toFun F :=
    { support := F.support.filter (fun m => w m * F m ≠ 0)
      toFun := fun m => w m * F m
      mem_support_toFun := fun m => by
        simp only [Finset.mem_filter, Finsupp.mem_support_iff, and_iff_right_iff_imp]
        intro h h0
        exact h (by simp [h0]) }
  map_add' F G := by
    ext m
    change w m * (F m + G m) = w m * F m + w m * G m
    ring
  map_smul' c F := by
    ext m
    change w m * (c * F m) = c * (w m * F m)
    ring

@[simp]
lemma diagShift_apply (w : ℕ → ℝ) (F : ℕ →₀ ℝ) (m : ℕ) :
    diagShift w F m = w m * F m := rfl

lemma diagShift_iterate_apply (w : ℕ → ℝ) (k : ℕ) (F : ℕ →₀ ℝ) (m : ℕ) :
    ((diagShift w)^[k] F) m = (w m) ^ k * F m := by
  induction k generalizing F with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', diagShift_apply, ih, pow_succ']
    ring

def finsuppInner (F G : ℕ →₀ ℝ) : ℝ :=
  F.sum fun m a => a * G m

lemma finsuppInner_eq_sum (F G : ℕ →₀ ℝ) {s : Finset ℕ} (hs : F.support ⊆ s) :
    finsuppInner F G = ∑ m ∈ s, F m * G m := by
  unfold finsuppInner
  exact Finsupp.sum_of_support_subset F hs _ (fun m _ => by simp)

lemma finsuppInner_symm (F G : ℕ →₀ ℝ) : finsuppInner F G = finsuppInner G F := by
  rw [finsuppInner_eq_sum F G Finset.subset_union_left,
    finsuppInner_eq_sum G F Finset.subset_union_right]
  exact Finset.sum_congr rfl fun m _ => mul_comm _ _

lemma finsuppInner_add_left (F G H : ℕ →₀ ℝ) :
    finsuppInner (F + G) H = finsuppInner F H + finsuppInner G H := by
  unfold finsuppInner
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

lemma finsuppInner_smul_left (c : ℝ) (F G : ℕ →₀ ℝ) :
    finsuppInner (c • F) G = c * finsuppInner F G := by
  unfold finsuppInner
  rw [Finsupp.sum_smul_index' (fun _ => zero_mul _)]
  simp only [Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

lemma finsuppInner_nonneg (F : ℕ →₀ ℝ) : 0 ≤ finsuppInner F F := by
  unfold finsuppInner Finsupp.sum
  exact Finset.sum_nonneg fun m _ => mul_self_nonneg _

lemma finsuppInner_vac_self :
    finsuppInner (Finsupp.single (0 : ℕ) (1 : ℝ)) (Finsupp.single (0 : ℕ) (1 : ℝ)) = 1 := by
  simp [finsuppInner]

lemma finsuppInner_vac_right (F : ℕ →₀ ℝ) :
    finsuppInner F (Finsupp.single (0 : ℕ) (1 : ℝ)) = F 0 := by
  rw [finsuppInner_symm]
  simp [finsuppInner]

lemma finsuppInner_diagShift_symm (w : ℕ → ℝ) (F G : ℕ →₀ ℝ) :
    finsuppInner (diagShift w F) G = finsuppInner F (diagShift w G) := by
  have hsub : (diagShift w F).support ⊆ F.support ∪ G.support := by
    intro m hm
    exact Finset.mem_union_left _ (Finset.mem_filter.mp hm).1
  rw [finsuppInner_eq_sum (diagShift w F) G hsub,
    finsuppInner_eq_sum F (diagShift w G) Finset.subset_union_left]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [diagShift_apply]
  ring

lemma finsuppInner_diagShift_nonneg {w : ℕ → ℝ} (hw : ∀ m, 0 ≤ w m) (F : ℕ →₀ ℝ) :
    0 ≤ finsuppInner F (diagShift w F) := by
  unfold finsuppInner Finsupp.sum
  refine Finset.sum_nonneg fun m _ => ?_
  simp only [diagShift_apply]
  have hsq : 0 ≤ F m * F m := mul_self_nonneg (F m)
  nlinarith [hw m]

lemma finsuppInner_diagShift_le {w : ℕ → ℝ} (hw : ∀ m, w m ≤ 1) (F : ℕ →₀ ℝ) :
    finsuppInner F (diagShift w F) ≤ finsuppInner F F := by
  unfold finsuppInner Finsupp.sum
  refine Finset.sum_le_sum fun m _ => ?_
  simp only [diagShift_apply]
  have hsq : 0 ≤ F m * F m := mul_self_nonneg (F m)
  nlinarith [hw m]

lemma diagShift_vac {w : ℕ → ℝ} (hw0 : w 0 = 1) :
    diagShift w (Finsupp.single (0 : ℕ) (1 : ℝ)) = Finsupp.single (0 : ℕ) (1 : ℝ) := by
  ext m
  by_cases hm : m = 0
  · subst hm; simp [hw0]
  · simp [hm]

def wilsonHierarchicalOS (β : ℝ) (hβ : 0 < β) : DiscreteOSSystem where
  Obs := ℕ →₀ ℝ
  vac := Finsupp.single 0 1
  osForm := finsuppInner
  osForm_add_left := finsuppInner_add_left
  osForm_smul_left := finsuppInner_smul_left
  osForm_symm := finsuppInner_symm
  osForm_nonneg := finsuppInner_nonneg
  osForm_vac := finsuppInner_vac_self
  shift := diagShift (su2WilsonRatio β)
  shift_vac := diagShift_vac (su2WilsonRatio_zero β)
  shift_symm := finsuppInner_diagShift_symm (su2WilsonRatio β)
  shift_nonneg := finsuppInner_diagShift_nonneg fun m => (su2WilsonRatio_pos hβ m).le
  shift_le := finsuppInner_diagShift_le fun m => su2WilsonRatio_le_one_of_pos hβ m

theorem wilsonHierarchicalOS_mass_gap (β : ℝ) (hβ : 0 < β) :
    HasTransferGap
      (osTransfer (wilsonHierarchicalOS β hβ))
      (osVac (wilsonHierarchicalOS β hβ))
      (-Real.log (su2WilsonRatio β 1)) := by
  have hpos1 : 0 < su2WilsonRatio β 1 := su2WilsonRatio_pos hβ 1
  have hlt1 : su2WilsonRatio β 1 < 1 := su2WilsonRatio_fund_lt_one hβ
  have hΔ : 0 < -Real.log (su2WilsonRatio β 1) := neg_pos.mpr (Real.log_neg hpos1 hlt1)
  refine hasTransferGap_of_exp_decay_const (wilsonHierarchicalOS β hβ) hΔ fun (F : ℕ →₀ ℝ) hFvac => ?_
  refine ⟨finsuppInner F F, finsuppInner_nonneg F, fun k => ?_⟩
  have hF0 : F 0 = 0 := by
    simpa [wilsonHierarchicalOS, finsuppInner_vac_right] using hFvac
  change finsuppInner F ((diagShift (su2WilsonRatio β))^[k] F) ≤
    finsuppInner F F * Real.exp (-(-Real.log (su2WilsonRatio β 1)) * (k : ℝ))
  have hexp : Real.exp (-(-Real.log (su2WilsonRatio β 1)) * (k : ℝ)) =
      (su2WilsonRatio β 1) ^ k := by
    rw [neg_neg, mul_comm, Real.exp_natCast_mul, Real.exp_log hpos1]
  rw [hexp]
  unfold finsuppInner Finsupp.sum
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun m hm => ?_
  dsimp only
  have hm_ne : m ≠ 0 := by
    intro h0
    subst h0
    exact (Finsupp.mem_support_iff.mp hm) hF0
  have hm_ge : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm_ne
  rw [diagShift_iterate_apply]
  have hpow_le : (su2WilsonRatio β m) ^ k ≤ (su2WilsonRatio β 1) ^ k :=
    pow_le_pow_left₀ (su2WilsonRatio_pos hβ m).le (su2WilsonRatio_le_fund hβ hm_ge) k
  have hsq : 0 ≤ F m * F m := mul_self_nonneg (F m)
  calc
    F m * ((su2WilsonRatio β m) ^ k * F m)
        = (F m * F m) * (su2WilsonRatio β m) ^ k := by ring
    _ ≤ (F m * F m) * (su2WilsonRatio β 1) ^ k := mul_le_mul_of_nonneg_left hpow_le hsq

def mkFlowRatio (β : ℝ) (m k : ℕ) : ℝ :=
  (su2WilsonRatio β m) ^ (4 ^ k)

theorem mk_su2_rg_flows_to_confinement {β : ℝ} (hβ : 0 < β) {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun k : ℕ => mkFlowRatio β m k) atTop (nhds 0) := by
  have hpos : 0 ≤ su2WilsonRatio β m := (su2WilsonRatio_pos hβ m).le
  have hlt : su2WilsonRatio β m < 1 :=
    (su2WilsonRatio_le_fund hβ hm).trans_lt (su2WilsonRatio_fund_lt_one hβ)
  have hpow : Tendsto (fun n : ℕ => (su2WilsonRatio β m) ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hpos hlt
  have h4 : Tendsto (fun k : ℕ => (4 : ℕ) ^ k) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N => ⟨N, fun k hk =>
      hk.trans (Nat.lt_pow_self (by norm_num : 1 < 4)).le⟩
  exact hpow.comp h4

def su2ContinuumLimitOS (Δ : ℝ) (hΔ : 0 < Δ) : ContinuousOSSystem where
  Obs := ℕ →₀ ℝ
  vac := Finsupp.single 0 1
  osForm := finsuppInner
  osForm_add_left := finsuppInner_add_left
  osForm_smul_left := finsuppInner_smul_left
  osForm_symm := finsuppInner_symm
  osForm_nonneg := finsuppInner_nonneg
  osForm_vac := finsuppInner_vac_self
  shift t := diagShift (fun m => Real.exp (-((4 / 3 : ℝ) * Δ * su2Casimir m) * t))
  shift_zero := by
    ext F m
    simp
  shift_add {s t} _ _ F := by
    ext m
    simp only [diagShift_apply, ← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  shift_vac {t} _ := diagShift_vac (by simp [su2Casimir_zero])
  shift_symm {t} _ := finsuppInner_diagShift_symm _
  shift_nonneg {t} _ := finsuppInner_diagShift_nonneg fun _ => (Real.exp_pos _).le
  shift_le {t} ht := finsuppInner_diagShift_le fun m => by
    rw [Real.exp_le_one_iff]
    have hC := su2Casimir_nonneg m
    have hprod : 0 ≤ (4 / 3 : ℝ) * Δ * su2Casimir m * t := by positivity
    linarith

def su2HierarchicalBeta (k : ℕ) : ℝ := (k : ℝ) + 1

lemma su2HierarchicalBeta_pos (k : ℕ) : 0 < su2HierarchicalBeta k := by
  unfold su2HierarchicalBeta; positivity

lemma su2HierarchicalBeta_tendsto_atTop : Tendsto su2HierarchicalBeta atTop atTop :=
  tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop

def su2HierarchicalSpacing (Δ : ℝ) (k : ℕ) : ℝ :=
  -Real.log (su2WilsonRatio (su2HierarchicalBeta k) 1) / Δ

theorem su2HierarchicalSpacing_pos {Δ : ℝ} (hΔ : 0 < Δ) (k : ℕ) :
    0 < su2HierarchicalSpacing Δ k := by
  unfold su2HierarchicalSpacing
  have hβ := su2HierarchicalBeta_pos k
  have hlog : Real.log (su2WilsonRatio (su2HierarchicalBeta k) 1) < 0 :=
    Real.log_neg (su2WilsonRatio_pos hβ 1) (su2WilsonRatio_fund_lt_one hβ)
  exact div_pos (neg_pos.mpr hlog) hΔ

theorem su2HierarchicalSpacing_tendsto_zero {Δ : ℝ} :
    Tendsto (su2HierarchicalSpacing Δ) atTop (nhds 0) := by
  unfold su2HierarchicalSpacing
  have hrat : Tendsto (fun k => su2WilsonRatio (su2HierarchicalBeta k) 1) atTop (nhds 1) :=
    (su2WilsonRatio_tendsto_one 1).comp su2HierarchicalBeta_tendsto_atTop
  have hlog : Tendsto (fun k => -Real.log (su2WilsonRatio (su2HierarchicalBeta k) 1))
      atTop (nhds (-Real.log 1)) :=
    (Real.continuousAt_log one_ne_zero).tendsto.comp hrat |>.neg
  simpa [Real.log_one] using hlog.div_const Δ

theorem wilsonHierarchicalOS_scaling_limit {Δ : ℝ} (hΔ : 0 < Δ)
    (F G : (su2ContinuumLimitOS Δ hΔ).Obs) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun k =>
        (wilsonHierarchicalOS (su2HierarchicalBeta k) (su2HierarchicalBeta_pos k)).osForm F
          ((wilsonHierarchicalOS (su2HierarchicalBeta k) (su2HierarchicalBeta_pos k)).shift^[
              Nat.floor (t / su2HierarchicalSpacing Δ k)] G))
      atTop
      (nhds ((su2ContinuumLimitOS Δ hΔ).osForm F ((su2ContinuumLimitOS Δ hΔ).shift t G))) := by
  dsimp only [su2ContinuumLimitOS] at F G
  have hlhs : ∀ k,
      (wilsonHierarchicalOS (su2HierarchicalBeta k) (su2HierarchicalBeta_pos k)).osForm F
        ((wilsonHierarchicalOS (su2HierarchicalBeta k) (su2HierarchicalBeta_pos k)).shift^[
            Nat.floor (t / su2HierarchicalSpacing Δ k)] G) =
      ∑ m ∈ F.support,
        F m * ((su2WilsonRatio (su2HierarchicalBeta k) m) ^
          Nat.floor (t / su2HierarchicalSpacing Δ k) * G m) := fun k => by
    change finsuppInner F ((diagShift (su2WilsonRatio (su2HierarchicalBeta k)))^[
      Nat.floor (t / su2HierarchicalSpacing Δ k)] G) = _
    unfold finsuppInner Finsupp.sum
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only
    rw [diagShift_iterate_apply]
  simp_rw [hlhs]
  change Tendsto _ atTop
    (nhds (∑ m ∈ F.support,
      F m * (Real.exp (-((4 / 3 : ℝ) * Δ * su2Casimir m) * t) * G m)))
  have hsum_tendsto : ∀ s : Finset ℕ,
      (∀ m ∈ s, Tendsto (fun k =>
          F m * ((su2WilsonRatio (su2HierarchicalBeta k) m) ^
            Nat.floor (t / su2HierarchicalSpacing Δ k) * G m))
        atTop (nhds (F m * (Real.exp (-((4 / 3 : ℝ) * Δ * su2Casimir m) * t) * G m)))) →
      Tendsto (fun k => ∑ m ∈ s,
          F m * ((su2WilsonRatio (su2HierarchicalBeta k) m) ^
            Nat.floor (t / su2HierarchicalSpacing Δ k) * G m))
        atTop (nhds (∑ m ∈ s,
          F m * (Real.exp (-((4 / 3 : ℝ) * Δ * su2Casimir m) * t) * G m))) := by
    intro s
    refine Finset.induction_on s (fun _ => by simp) fun a s ha ih h => ?_
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun m hm => h m (Finset.mem_insert_of_mem hm))
  refine hsum_tendsto F.support fun m _ => ?_
  have hmode : Tendsto (fun k =>
      (su2WilsonRatio (su2HierarchicalBeta k) m) ^ Nat.floor (t / su2HierarchicalSpacing Δ k))
      atTop (nhds (Real.exp (-((4 / 3 : ℝ) * Δ * su2Casimir m) * t))) := by
    cases m with
    | zero =>
      simp [su2WilsonRatio_zero, su2Casimir_zero]
    | succ j =>

      have hfloor_a : Tendsto (fun k =>
          (Nat.floor (t / su2HierarchicalSpacing Δ k) : ℝ) * su2HierarchicalSpacing Δ k)
          atTop (nhds t) := by
        have hlo : Tendsto (fun k => t - su2HierarchicalSpacing Δ k) atTop (nhds t) := by
          simpa using tendsto_const_nhds.sub (su2HierarchicalSpacing_tendsto_zero (Δ := Δ))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds (fun k => ?_) (fun k => ?_)
        · have ha := su2HierarchicalSpacing_pos hΔ k
          have hlt := Nat.lt_floor_add_one (t / su2HierarchicalSpacing Δ k)
          have hsub : t / su2HierarchicalSpacing Δ k - 1 ≤
              (Nat.floor (t / su2HierarchicalSpacing Δ k) : ℝ) := by linarith
          have hmul := mul_le_mul_of_nonneg_right hsub ha.le
          have heq : (t / su2HierarchicalSpacing Δ k - 1) * su2HierarchicalSpacing Δ k =
              t - su2HierarchicalSpacing Δ k := by field_simp [ha.ne']
          linarith
        · have ha := su2HierarchicalSpacing_pos hΔ k
          have hle : (Nat.floor (t / su2HierarchicalSpacing Δ k) : ℝ) ≤
              t / su2HierarchicalSpacing Δ k :=
            Nat.floor_le (div_nonneg ht ha.le)
          have hmul := mul_le_mul_of_nonneg_right hle ha.le
          rwa [div_mul_cancel₀ _ ha.ne'] at hmul
      have hnum : Tendsto (fun k =>
          su2HierarchicalBeta k * (-Real.log (su2WilsonRatio (su2HierarchicalBeta k) (j + 1))))
          atTop (nhds (2 * su2Casimir (j + 1))) :=
        (su2WilsonRatio_log_asymptotic (j + 1)).comp su2HierarchicalBeta_tendsto_atTop
      have hden : Tendsto (fun k =>
          su2HierarchicalBeta k * (-Real.log (su2WilsonRatio (su2HierarchicalBeta k) 1)))
          atTop (nhds (2 * su2Casimir 1)) :=
        (su2WilsonRatio_log_asymptotic 1).comp su2HierarchicalBeta_tendsto_atTop
      have hden_ne : 2 * su2Casimir 1 ≠ 0 := by rw [su2Casimir_one]; norm_num
      have hratio : Tendsto (fun k =>
          (su2HierarchicalBeta k * (-Real.log (su2WilsonRatio (su2HierarchicalBeta k) (j + 1)))) /
          (su2HierarchicalBeta k * (-Real.log (su2WilsonRatio (su2HierarchicalBeta k) 1))))
          atTop (nhds ((2 * su2Casimir (j + 1)) / (2 * su2Casimir 1))) :=
        hnum.div hden hden_ne
      have harg : Tendsto (fun k =>
          -((Nat.floor (t / su2HierarchicalSpacing Δ k) : ℝ) * su2HierarchicalSpacing Δ k) * Δ *
            ((su2HierarchicalBeta k * (-Real.log (su2WilsonRatio (su2HierarchicalBeta k) (j + 1)))) /
             (su2HierarchicalBeta k * (-Real.log (su2WilsonRatio (su2HierarchicalBeta k) 1)))))
          atTop (nhds (-t * Δ * ((2 * su2Casimir (j + 1)) / (2 * su2Casimir 1)))) :=
        ((hfloor_a.neg).mul tendsto_const_nhds).mul hratio
      have harg_val : -t * Δ * ((2 * su2Casimir (j + 1)) / (2 * su2Casimir 1)) =
          -((4 / 3 : ℝ) * Δ * su2Casimir (j + 1)) * t := by
        rw [su2Casimir_one]; ring
      rw [harg_val] at harg
      have hexp := Real.continuous_exp.continuousAt.tendsto.comp harg
      refine hexp.congr fun k => ?_
      have hβ := su2HierarchicalBeta_pos k
      have hpos_m : 0 < su2WilsonRatio (su2HierarchicalBeta k) (j + 1) :=
        su2WilsonRatio_pos hβ (j + 1)
      have hpos_1 : 0 < su2WilsonRatio (su2HierarchicalBeta k) 1 :=
        su2WilsonRatio_pos hβ 1
      have hlog1_ne : Real.log (su2WilsonRatio (su2HierarchicalBeta k) 1) ≠ 0 :=
        (Real.log_neg hpos_1 (su2WilsonRatio_fund_lt_one hβ)).ne
      dsimp only [Function.comp_apply, su2HierarchicalSpacing]
      have harg_eq :
          -(↑⌊t / (-Real.log (su2WilsonRatio (su2HierarchicalBeta k) 1) / Δ)⌋₊ *
              (-Real.log (su2WilsonRatio (su2HierarchicalBeta k) 1) / Δ)) * Δ *
            (su2HierarchicalBeta k * -Real.log (su2WilsonRatio (su2HierarchicalBeta k) (j + 1)) /
              (su2HierarchicalBeta k * -Real.log (su2WilsonRatio (su2HierarchicalBeta k) 1))) =
          (Nat.floor (t / (-Real.log (su2WilsonRatio (su2HierarchicalBeta k) 1) / Δ)) : ℝ) *
            Real.log (su2WilsonRatio (su2HierarchicalBeta k) (j + 1)) := by
        field_simp [hΔ.ne', hβ.ne', hlog1_ne]
      rw [harg_eq, Real.exp_natCast_mul, Real.exp_log hpos_m]
  exact tendsto_const_nhds.mul (hmode.mul tendsto_const_nhds)

theorem hierarchical_su2_continuum_mass_gap (Δ : ℝ) (hΔ : 0 < Δ) :
    HasContinuousGap
      (osContSemigroup (su2ContinuumLimitOS Δ hΔ))
      (osContVac (su2ContinuumLimitOS Δ hΔ)) Δ := by
  refine os_scaling_limit_preserves_mass_gap
    (su2ContinuumLimitOS Δ hΔ)
    (fun k => wilsonHierarchicalOS (su2HierarchicalBeta k) (su2HierarchicalBeta_pos k))
    (fun _ => id)
    (fun _ => rfl)
    (su2HierarchicalSpacing Δ)
    (su2HierarchicalSpacing_pos hΔ)
    su2HierarchicalSpacing_tendsto_zero
    (fun k => -Real.log (su2WilsonRatio (su2HierarchicalBeta k) 1))
    Δ hΔ
    (fun k => by
      unfold su2HierarchicalSpacing
      rw [mul_div_cancel₀ _ hΔ.ne'])
    (fun k => (os_discrete_mass_gap_iff_exp_decay _ _).mp
      (wilsonHierarchicalOS_mass_gap (su2HierarchicalBeta k) (su2HierarchicalBeta_pos k)))
    (fun F G t ht => wilsonHierarchicalOS_scaling_limit hΔ F G ht)

end SU2BesselAndRG

section ConditionalYM4D

structure UniformRGCrossover4D (S_cont : ContinuousOSSystem) (β₀ μ₀ g₀ c : ℝ) where
  hβ₀ : 0 < β₀
  hμ₀ : 0 < μ₀
  hg₀ : 0 < g₀
  hc : 0 < c
  lattice : ℕ → DiscreteOSSystem
  embed : ∀ k, S_cont.Obs → (lattice k).Obs
  embed_vac : ∀ k, embed k S_cont.vac = (lattice k).vac
  spacing : ℕ → ℝ
  spacing_pos : ∀ k, 0 < spacing k
  spacing_tendsto_zero : Tendsto spacing atTop (nhds 0)
  lattice_gap : ∀ k, ∃ m_k : ℝ,
    (c * lambdaYM β₀ μ₀ g₀) * spacing k ≤ m_k ∧
    ∀ F : (lattice k).Obs, (lattice k).osForm F (lattice k).vac = 0 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
        (lattice k).osForm F ((lattice k).shift^[n] F) ≤ C * Real.exp (-m_k * (n : ℝ))
  scaling_limit : ∀ (F G : S_cont.Obs) {t : ℝ}, 0 ≤ t →
    Tendsto (fun k => (lattice k).osForm (embed k F)
      ((lattice k).shift^[Nat.floor (t / spacing k)] (embed k G)))
      atTop (nhds (S_cont.osForm F (S_cont.shift t G)))

theorem ym4d_continuum_mass_gap_of_rg_crossover
    {S_cont : ContinuousOSSystem} {β₀ μ₀ g₀ c : ℝ}
    (h : UniformRGCrossover4D S_cont β₀ μ₀ g₀ c) :
    HasContinuousGap (osContSemigroup S_cont) (osContVac S_cont) (c * lambdaYM β₀ μ₀ g₀) ∧
      0 < c * lambdaYM β₀ μ₀ g₀ := by
  have hΔ : 0 < c * lambdaYM β₀ μ₀ g₀ := mul_pos h.hc (lambdaYM_pos h.hμ₀)
  let m : ℕ → ℝ := fun k => Classical.choose (h.lattice_gap k)
  have hm_spec : ∀ k, (c * lambdaYM β₀ μ₀ g₀) * h.spacing k ≤ m k ∧
      ∀ F : (h.lattice k).Obs, (h.lattice k).osForm F (h.lattice k).vac = 0 →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
          (h.lattice k).osForm F ((h.lattice k).shift^[n] F) ≤ C * Real.exp (-m k * (n : ℝ)) :=
    fun k => Classical.choose_spec (h.lattice_gap k)
  have hgap : ∀ k, HasTransferGap (osTransfer (h.lattice k)) (osVac (h.lattice k)) (m k) := by
    intro k
    have hm_pos : 0 < m k :=
      (mul_pos hΔ (h.spacing_pos k)).trans_le (hm_spec k).1
    exact hasTransferGap_of_exp_decay_const (h.lattice k) hm_pos (hm_spec k).2
  refine ⟨?_, hΔ⟩
  exact os_scaling_limit_transfer_gap_preserves_mass_gap S_cont h.lattice h.embed h.embed_vac
    h.spacing h.spacing_pos h.spacing_tendsto_zero m (c * lambdaYM β₀ μ₀ g₀) hΔ
    (fun k => (hm_spec k).1) hgap (fun F G t ht => h.scaling_limit F G ht)

theorem ym4d_su2_continuum_mass_gap_of_rg_crossover
    {S_cont : ContinuousOSSystem} {μ₀ g₀ c : ℝ}
    (h : UniformRGCrossover4D S_cont (22 / 3) μ₀ g₀ c) :
    HasContinuousGap (osContSemigroup S_cont) (osContVac S_cont)
      (c * lambdaYM (22 / 3) μ₀ g₀) ∧
      0 < c * lambdaYM (22 / 3) μ₀ g₀ :=
  ym4d_continuum_mass_gap_of_rg_crossover h

theorem ym4d_su3_continuum_mass_gap_of_rg_crossover
    {S_cont : ContinuousOSSystem} {μ₀ g₀ c : ℝ}
    (h : UniformRGCrossover4D S_cont 11 μ₀ g₀ c) :
    HasContinuousGap (osContSemigroup S_cont) (osContVac S_cont)
      (c * lambdaYM 11 μ₀ g₀) ∧
      0 < c * lambdaYM 11 μ₀ g₀ :=
  ym4d_continuum_mass_gap_of_rg_crossover h

theorem ym4d_mass_gap_rg_invariant
    {S_cont : ContinuousOSSystem} {β₀ μ₀ g₀ c μ : ℝ}
    (h : UniformRGCrossover4D S_cont β₀ μ₀ g₀ c)
    (hμ : lambdaYM β₀ μ₀ g₀ < μ) :
    c * lambdaYM β₀ μ (Real.sqrt (rgRunningCouplingSq β₀ μ₀ g₀ μ)) =
      c * lambdaYM β₀ μ₀ g₀ ∧
    HasContinuousGap (osContSemigroup S_cont) (osContVac S_cont)
      (c * lambdaYM β₀ μ (Real.sqrt (rgRunningCouplingSq β₀ μ₀ g₀ μ))) := by
  have hinv : lambdaYM β₀ μ (Real.sqrt (rgRunningCouplingSq β₀ μ₀ g₀ μ)) =
      lambdaYM β₀ μ₀ g₀ :=
    lambdaYM_rg_invariant h.hβ₀ h.hμ₀ h.hg₀ hμ
  refine ⟨by rw [hinv], ?_⟩
  rw [hinv]
  exact (ym4d_continuum_mass_gap_of_rg_crossover h).1

end ConditionalYM4D

end YMMassGap
end
