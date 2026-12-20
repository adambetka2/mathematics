module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Probability.Distributions.Cauchy

/-! The Cauchy law converts real-time characters to the Euclidean decay kernel. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Real
open scoped FourierTransform

namespace YMMassGap.ContinuumBridge

private def decay (x : ℝ) : ℂ := Real.exp (-2 * π * |x|)

private lemma fourier_decay :
    𝓕 decay = fun w => (cauchyPDFReal 0 1 w : ℂ) := by
  funext w
  let a : ℂ := 2 * π * (1 - w * Complex.I)
  let b : ℂ := 2 * π * (1 + w * Complex.I)
  have ha : 0 < a.re := by simp [a]; positivity
  have hb : 0 < b.re := by simp [b]; positivity
  let F (x : ℝ) := Complex.exp (↑(-2 * π * inner ℝ x w) * Complex.I) • decay x
  have left : EqOn F (fun x => Complex.exp (a * x)) (Iic 0) := by
    intro x hx
    dsimp only [F, decay, a]
    rw [Real.inner_apply, abs_of_nonpos hx, smul_eq_mul, Complex.ofReal_exp, ← Complex.exp_add]
    push_cast
    congr 1
    ring
  have right : EqOn F (fun x => Complex.exp (-b * x)) (Ioi 0) := by
    intro x hx
    dsimp only [F, decay, b]
    rw [Real.inner_apply, abs_of_pos hx, smul_eq_mul, Complex.ofReal_exp, ← Complex.exp_add]
    push_cast
    congr 1
    ring
  have hb' : (-b).re < 0 := by simpa using hb
  rw [Real.fourier_eq', ← intervalIntegral.integral_Iic_add_Ioi
    ((integrableOn_exp_mul_complex_Iic ha 0).congr_fun left.symm measurableSet_Iic)
    ((integrableOn_exp_mul_complex_Ioi hb' 0).congr_fun right.symm measurableSet_Ioi),
    setIntegral_congr_fun measurableSet_Iic left, setIntegral_congr_fun measurableSet_Ioi right,
    integral_exp_mul_complex_Iic ha, integral_exp_mul_complex_Ioi hb']
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq,
    cauchyPDFReal_def, NNReal.coe_one, mul_one, sub_zero, one_pow, Complex.ofReal_mul,
    Complex.ofReal_inv]
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have hw : (((w ^ 2 + 1 : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  field_simp [Complex.ne_zero_of_re_pos ha, Complex.ne_zero_of_re_pos hb]
  dsimp [a, b]
  push_cast
  ring_nf
  simp [Complex.I_sq]

/-- A probability law whose characteristic function is the exponential of minus
the absolute value. Fourier inversion uses the argument `t / (2π)`. -/
theorem cauchy_char (t : ℝ) :
    charFun (cauchyMeasure 0 1) t = (Real.exp (-|t|) : ℂ) := by
  have hf : Integrable decay := by
    apply Integrable.ofReal (f := fun x : ℝ => Real.exp (-2 * π * |x|))
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    refine IntegrableOn.union ?_ ?_
    · refine (integrableOn_exp_mul_Iic (a := 2 * π) (by positivity) 0).congr_fun ?_ measurableSet_Iic
      intro x hx
      simp [abs_of_nonpos hx]
    · refine (integrableOn_exp_mul_Ioi (a := -2 * π) (by simp; positivity) 0).congr_fun ?_ measurableSet_Ioi
      intro x hx
      simp [abs_of_pos hx]
  have hF : Integrable (𝓕 decay) := by
    rw [fourier_decay]
    exact (integrable_cauchyPDFReal _).ofReal
  have inv := hf.fourierInv_fourier_eq hF
    (v := t / (2 * π)) (by unfold decay; fun_prop)
  rw [fourier_decay, Real.fourierInv_eq'] at inv
  have val : decay (t / (2 * π)) = (Real.exp (-|t|) : ℂ) := by
    unfold decay
    rw [abs_div, abs_of_pos (show 0 < 2 * π by positivity), neg_mul, neg_mul,
      mul_div_cancel₀ _ (by positivity)]
  rw [← val, ← inv, charFun_apply_real, cauchyMeasure_of_scale_ne_zero _ one_ne_zero,
    integral_withDensity_eq_integral_toReal_smul (measurable_cauchyPDF _ _)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [cauchyPDF_def, ENNReal.toReal_ofReal (cauchyPDF_pos _ one_ne_zero _).le,
    Complex.real_smul, smul_eq_mul, mul_comm, Real.inner_apply]
  have h : 2 * π * (x * (t / (2 * π))) = t * x := by field_simp
  rw [h, Complex.ofReal_mul]

end YMMassGap.ContinuumBridge
