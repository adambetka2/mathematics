module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.L2Space

/-! Spectral localization by averaging a single real-time orbit. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory FourierTransform Real
open scoped ComplexConjugate

namespace YMMassGap.ContinuumBridge

/-- Filtering by the Fourier transform of a Schwartz function multiplies
the scalar energy law by its squared modulus. -/
theorem filter_law {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (U : ℝ → H ≃ₗᵢ[ℂ] H)
    (add : ∀ a b x, U (a + b) x = U a (U b x)) (x : H)
    (hc : Continuous (fun t => U t x)) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hf : ∀ a, inner ℂ x (U a x) = charFun μ a) (g : SchwartzMap ℝ ℂ) :
    ∃ y : H, ∀ t : ℝ, inner ℂ y (U t y) =
      ∫ E, Complex.exp (↑(t * E) * Complex.I) * (↑(‖g E‖ ^ 2) : ℂ) ∂μ := by
  let F (s : ℝ) := 𝓕 g s • U (2 * π * s) x
  let y := ∫ s, F s
  have intF : Integrable F := by
    refine ((𝓕 g).integrable.norm.mul_const ‖x‖).mono'
      ((𝓕 g).continuous.smul (hc.comp (continuous_const.mul continuous_id))).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun s => by simp [F, norm_smul]
  have lift (z : H) (f : ℝ → ℂ) (cf : Continuous f) (fi : Integrable f μ)
      (hz : ∀ t : ℝ, inner ℂ z (U t x) = ∫ E, Complex.exp (↑(t * E) * Complex.I) * f E ∂μ)
      (t : ℝ) :
      inner ℂ z (U t y) = ∫ E, Complex.exp (↑(t * E) * Complex.I) * (f E * g E) ∂μ := by
    have eq : inner ℂ z (U t y) = ∫ s, inner ℂ z (U t (F s)) :=
      (((innerSL ℂ z).comp (U t).toContinuousLinearEquiv.toContinuousLinearMap).integral_comp_comm intF).symm
    rw [eq]
    simp_rw [F, map_smul, inner_smul_right, ← add, hz, ← integral_const_mul]
    rw [integral_integral_swap]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun E => ?_)
      have inv : (∫ s : ℝ, Complex.exp (↑(2 * π * (s * E)) * Complex.I) * 𝓕 g s) = g E := by
        simpa only [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', Real.inner_apply, smul_eq_mul]
          using DFunLike.congr_fun (fourierInv_fourier_eq (F := SchwartzMap ℝ ℂ) g) E
      dsimp only
      conv_rhs => rw [← inv, ← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
      dsimp only
      rw [add_mul, Complex.ofReal_add, add_mul, Complex.exp_add, mul_assoc (2 * π)]
      ring
    · refine ((𝓕 g).integrable.norm.mul_prod fi.norm).mono'
        (show Continuous _ by unfold Function.uncurry; fun_prop).aestronglyMeasurable ?_
      exact Filter.Eventually.of_forall fun z => by
        simp only [Function.uncurry, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, le_refl]
  have xy (t : ℝ) : inner ℂ x (U t y) = ∫ E, Complex.exp (↑(t * E) * Complex.I) * g E ∂μ := by
    simpa using lift x (fun _ => 1) continuous_const (integrable_const _) (by
      intro a
      simp [hf, charFun_apply_real]) t
  have yx (t : ℝ) : inner ℂ y (U t x) = ∫ E, Complex.exp (↑(t * E) * Complex.I) * conj (g E) ∂μ := by
    have zero (v : H) : U 0 v = v := (U 0).injective (by rw [← add, zero_add])
    rw [← (U (-t)).inner_map_map, ← add, neg_add_cancel, zero,
      ← inner_conj_symm, xy, ← integral_conj]
    simp [← Complex.exp_conj]
  have gi : Integrable (fun E => conj (g E)) μ :=
    (g.toBoundedContinuousFunction.integrable μ).norm.mono'
      g.continuous.conj.aestronglyMeasurable (Filter.Eventually.of_forall fun E => by simp)
  refine ⟨y, fun t => ?_⟩
  simpa only [Complex.conj_mul', Complex.ofReal_pow] using
    lift y (fun E => conj (g E)) g.continuous.conj gi yx t

end YMMassGap.ContinuumBridge
