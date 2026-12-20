module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! A one-sided spectral law controls the derivative at zero without a moment hypothesis. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Topology Set
namespace YMMassGap.ContinuumBridge

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

/-- Integrating in time first gives a nonnegative kernel on positive energies. -/
private theorem im_integral (hp : ∀ᵐ E ∂μ, 0 ≤ E) {b : ℝ} (hb : 0 < b) :
    0 ≤ ∫ t in (0 : ℝ)..b, (charFun μ t).im := by
  have eq (t : ℝ) : (charFun μ t).im = ∫ E, Real.sin (t * E) ∂μ := by
    have hi : Integrable (fun E : ℝ => Complex.exp (t * E * Complex.I)) μ := by
      refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun E => ?_)
      simp [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
    rw [charFun_apply_real, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hi]
    simp [← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hi : Integrable (Function.uncurry (fun t E : ℝ => Real.sin (t * E)))
      ((volume.restrict (Ioc 0 b)).prod μ) := by
    refine (integrable_const (1 : ℝ)).mono' (by unfold Function.uncurry; fun_prop)
      (Eventually.of_forall fun z => Real.abs_sin_le_one _)
  simp_rw [eq]
  rw [intervalIntegral.integral_of_le hb.le, integral_integral_swap hi]
  apply integral_nonneg_of_ae
  filter_upwards [hp] with E hE
  rw [← intervalIntegral.integral_of_le hb.le]
  rcases hE.eq_or_lt with rfl | he
  · simp
  rw [intervalIntegral.integral_comp_mul_right Real.sin he.ne', integral_sin,
    zero_mul, Real.cos_zero, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr he.le) (sub_nonneg.mpr (Real.cos_le_one _))

/-- If the derivative exists, its imaginary part cannot be negative.
No interchange of differentiation and spectral integration is needed. -/
theorem nonneg_derivative (hp : ∀ᵐ E ∂μ, 0 ≤ E) {v : ℂ} (hd : HasDerivAt (charFun μ) v 0) :
    0 ≤ v.im := by
  by_contra! h
  have neg : ∀ᶠ t : ℝ in 𝓝[>] 0, (charFun μ t).im < 0 := by
    have lim := (Complex.continuous_im.tendsto v).comp hd.tendsto_slope_zero_right
    filter_upwards [lim.eventually_lt_const h, self_mem_nhdsWithin] with t ht ht0
    simp only [Function.comp_apply, zero_add, charFun_zero, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_im, Complex.ofReal_re, Complex.sub_im, sub_zero, zero_mul, add_zero] at ht
    exact neg_of_mul_neg_right ht (inv_nonneg.mpr (le_of_lt ht0))
  obtain ⟨b, hb, hneg⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp neg
  have lt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun t => (charFun μ t).im) (g := fun _ => 0) (show 0 < b from hb)
    (Complex.continuous_im.comp continuous_charFun).continuousOn continuousOn_const
    (fun _ ht => (hneg ht).le) ⟨b, ⟨le_of_lt hb, le_rfl⟩, hneg ⟨hb, le_rfl⟩⟩
  exact (im_integral hp hb).not_gt (by simpa using lt)

end YMMassGap.ContinuumBridge
