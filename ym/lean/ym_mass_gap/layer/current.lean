module

public import ym_mass_gap.layer.precision

/-! From two signed twist integrals to a transverse response estimate. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Real
namespace YMMassGap.Layer

theorem scalar {D : ℝ} (x : ℝ) :
    x^2 ≤ 4*D^2+16*(exp x+exp (-x))*(exp D)⁻¹ := by
  rcases le_total |x| (2*D) with h|h
  · have l := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at l
    linarith only [l,show 0 ≤ 16*(exp x+exp (-x))*(exp D)⁻¹ by positivity]
  have e : exp |x| ≤ exp x + exp (-x) := by
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]; linarith [exp_pos (-x)]
    · rw [abs_of_nonpos hx]; linarith [exp_pos x]
  have t : |x|/2 ≤ exp ((|x|-D)/2) * 2 := by
    linarith [add_one_le_exp ((|x|-D)/2)]
  have l := pow_le_pow_left₀ (by positivity : 0 ≤ |x|/2) t 2
  rw [div_pow,sq_abs,mul_pow,←exp_natCast_mul] at l
  norm_num at l
  have hh : exp (2*((|x|-D)/2)) = exp |x| *(exp D)⁻¹ := by
    rw [show (2:ℝ)*((|x|-D)/2) = |x|-D by ring,exp_sub,div_eq_mul_inv]
  rw [hh] at l
  linarith only [l,mul_le_mul_of_nonneg_right e (inv_pos.mpr (exp_pos D)).le,
    sq_nonneg D]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- The parameter D can be logarithmic in the coupling, regardless of
the number of perturbation sites. -/
theorem variance {D : ℝ} (J : X → ℝ)
    (hj : Integrable (fun x => J x ^ 2) μ)
    (hp : Integrable (fun x => exp (J x/8)) μ)
    (hm : Integrable (fun x => exp (-(J x/8))) μ)
    (bound : (∫ x, exp (J x/8) ∂μ) + (∫ x, exp (-(J x/8)) ∂μ) ≤ exp D) :
    (∫ x, J x^2 ∂μ) ≤ 64*(4*D^2 + 16) := by
  have f := (hp.add hm).const_mul 16
  have g := f.mul_const (exp D)⁻¹
  have h := integral_mono (hj.div_const 64)
    ((integrable_const (μ := μ) (4*D^2)).add g)
    (fun x => by
      change J x^2/64 ≤ 4*D^2 + 16*(exp (J x/8)+exp (-(J x/8)))*(exp D)⁻¹
      linarith only [scalar (D := D) (J x/8)])
  have z := integral_add (integrable_const (4*D^2)) g
  have w := integral_add hp hm
  simp only [Pi.add_apply] at h z w
  rw [z, integral_const, probReal_univ, one_smul, integral_mul_const,
    integral_const_mul,w,integral_div] at h
  have e := mul_le_mul_of_nonneg_right bound (inv_pos.mpr (exp_pos D)).le
  rw [mul_inv_cancel₀ (exp_pos _).ne'] at e
  linarith only [h,e]

end YMMassGap.Layer
