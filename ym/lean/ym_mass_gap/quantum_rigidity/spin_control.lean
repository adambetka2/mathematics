module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Infinite-ring spin control from shift-bits.md §5

The Fourier integral is the starting point. The estimate concerns the
spatially differenced heat kernel. The coefficient is evaluated by an
integrable total derivative, with dominated convergence on the entire line.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Real Filter Set
open scoped Topology
namespace YMMassGap.SpinControl

def kernel (t θ : ℝ) :=
  if |θ| ≤ π then sin (θ/2)^2 * exp (-4*t*sin (θ/2)^2) else 0

def rho (t : ℝ) := (∫ θ, kernel t θ) / (2*π)

theorem integral_form (t : ℝ) :
    rho t = (∫ θ in Icc (-π) π, sin (θ/2)^2 * exp (-4*t*sin (θ/2)^2)) / (2*π) := by
  rw [← integral_indicator measurableSet_Icc]
  simp only [rho,kernel,indicator,mem_Icc,abs_le]

theorem gaussian_int {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ => x^2 * exp (-b*x^2)) := by
  simpa only [Real.rpow_two] using
    integrable_rpow_mul_exp_neg_mul_sq hb (by norm_num : (-1:ℝ) < 2)

theorem gaussian_moment :
    (∫ x : ℝ, x^2 * exp (-1*x^2)) = √π / 2 := by
  let g (x : ℝ) := exp (-1*x^2)
  have diff (x : ℝ) : HasDerivAt (fun y => y*g y) (g x - 2*(x^2*g x)) x := by
    convert (hasDerivAt_id' x).mul ((((hasDerivAt_id' x).pow 2).const_mul (-1)).exp) using 1
    simp only [g,Pi.pow_apply]
    ring
  have a : Integrable g := integrable_exp_neg_mul_sq one_pos
  have c : Integrable (fun x => 2*(x^2*g x)) := (gaussian_int one_pos).const_mul _
  have d : Integrable (fun x => g x - 2*(x^2*g x)) := a.sub c
  have e := integral_eq_zero_of_hasDerivAt_of_integrable diff d
    (integrable_mul_exp_neg_mul_sq one_pos)
  rw [integral_sub a c,integral_const_mul] at e
  unfold g at e
  rw [integral_gaussian,div_one] at e
  linarith only [e]

def scaled (R z : ℝ) := R^2 * kernel (R^2) (z/R)

theorem bound {R : ℝ} (hr : 0 < R) (z : ℝ) :
    ‖scaled R z‖ ≤ z^2/4 * exp (-(4/π^2)*z^2) := by
  unfold scaled kernel
  split
  · rename_i h
    have hu := pow_le_pow_left₀ (abs_nonneg _) (abs_sin_le_abs (x := z/R/2)) 2
    have hl := pow_le_pow_left₀ (by positivity : 0 ≤ 2/π*|z/R/2|)
      (mul_abs_le_abs_sin (x := z/R/2) (by
        rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
        exact div_le_div_of_nonneg_right h (by norm_num))) 2
    rw [sq_abs, sq_abs] at hu
    rw [mul_pow,sq_abs,sq_abs] at hl
    have a : R^2 * sin (z/R/2)^2 ≤ z^2/4 := by
      rw [div_div]
      field_simp at hu
      nlinarith only [hu,sq_nonneg z]
    have b : -4*R^2*sin (z/R/2)^2 ≤ -(4/π^2)*z^2 := by
      field_simp at hl ⊢
      linarith only [hl]
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),← mul_assoc]
    exact mul_le_mul a (exp_le_exp.mpr b) (exp_pos _).le (by positivity)
  · rw [mul_zero,norm_zero]
    positivity

theorem pointwise (z : ℝ) :
    Tendsto (fun R => scaled R z) atTop (𝓝 ((z^2 * exp (-1*z^2))/4)) := by
  have t : Tendsto (fun R : ℝ => z/R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have s := (continuous_sinc.tendsto 0).comp (show Tendsto (fun R : ℝ => z/R/2) atTop
    (𝓝 0) by simpa using t.div_const 2)
  simp only [Function.comp_def,sinc_zero] at s
  have u := ((s.const_mul (z/2)).pow 2)
  have e := u.mul (Real.continuous_exp.continuousAt.tendsto.comp (u.const_mul (-4)))
  simp only [Function.comp_def] at e
  rw [show (z/2*1)^2 * exp (-4*(z/2*1)^2) = z^2 * exp (-1*z^2)/4 by
    rw [show -4*(z/2*1)^2 = -1*z^2 by ring]; ring] at e
  apply e.congr'
  filter_upwards [eventually_gt_atTop 0, t.abs.eventually_lt_const
    (by simpa using pi_pos : |(0:ℝ)| < π)] with R hr h
  simp only [scaled,kernel,ite_eq_left h.le]
  by_cases hz : z = 0
  · simp [hz]
  rw [sinc_of_ne_zero (by positivity : z/R/2 ≠ 0)]
  have l : z/2*(sin (z/R/2)/(z/R/2)) = R*sin (z/R/2) := by field_simp
  rw [l,mul_pow,← mul_assoc]
  ring

theorem scale_integral {R : ℝ} (hr : 0 < R) :
    (∫ z, scaled R z) / (2*π) = R^3*rho (R^2) := by
  simp_rw [scaled, div_eq_inv_mul _ R]
  rw [integral_const_mul, Measure.integral_comp_mul_left, inv_inv, abs_of_pos hr,
    smul_eq_mul,rho]
  ring

theorem limit_scaled :
    Tendsto (fun R : ℝ => R^3*rho (R^2)) atTop (𝓝 (1/(16*√π))) := by
  have h : Tendsto (fun R => ∫ z, scaled R z) atTop (𝓝 (∫ z:ℝ, z^2*exp (-1*z^2)/4)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun z:ℝ => z^2/4* exp (-(4/π^2)*z^2))
    · exact Eventually.of_forall fun R =>
        (show Measurable (scaled R) by
          unfold scaled kernel
          exact measurable_const.mul (Measurable.ite (measurableSet_le (by fun_prop)
            measurable_const) (by fun_prop) measurable_const)).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop 0] with R hr
      exact Eventually.of_forall (bound hr)
    · simp_rw [div_mul_eq_mul_div]
      exact (gaussian_int (by positivity : 0 < 4/π^2)).div_const _
    · exact Eventually.of_forall pointwise
  rw [integral_div,gaussian_moment] at h
  have l := h.div_const (2*π)
  rw [show √π/2/4/(2*π) = 1/(16*√π) by
    have hroot := Real.sq_sqrt Real.pi_pos.le
    field_simp
    linarith] at l
  apply l.congr'
  filter_upwards [eventually_gt_atTop 0] with R hr using scale_integral hr

theorem asymptotic :
    Tendsto (fun n : ℕ => (√(n:ℝ))^3 * rho n) atTop (𝓝 (1/(16*√π))) := by
  simpa [Function.comp_def,Real.sq_sqrt] using
    limit_scaled.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

theorem ratio :
    Tendsto (fun n : ℕ => rho (n+1) / rho n) atTop (𝓝 1) := by
  have t : Tendsto (fun n : ℕ => (n:ℝ)/(n+1)) atTop (𝓝 1) := by
    have d := tendsto_const_nhds (x := (1:ℝ)) |>.sub tendsto_one_div_add_atTop_nhds_zero_nat
    rw [sub_zero] at d
    apply d.congr
    intro n
    field_simp
    ring
  have h := ((asymptotic.comp (tendsto_add_atTop_nat 1)).div asymptotic
    (by positivity)).mul (t.sqrt.pow 3)
  simp only [Function.comp_def, div_self (by positivity : 1/(16*√π) ≠ 0),
    Real.sqrt_one,one_pow,mul_one,Nat.cast_add,Nat.cast_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Pi.div_apply,Real.sqrt_div (by positivity)]
  field_simp

theorem tilted_square (t γ : ℝ) :
    0 ≤ rho t - 2*exp γ*rho (t+1) + (exp γ)^2*rho (t+2) := by
  let f (s θ : ℝ) := sin (θ/2)^2 * exp (-4*s*sin (θ/2)^2)
  have hi (s : ℝ) : IntegrableOn (f s) (Icc (-π) π) :=
    (show Continuous (f s) by unfold f; fun_prop).integrableOn_Icc
  have h1 := (hi (t+1)).const_mul (2*exp γ)
  have h2 := (hi (t+2)).const_mul ((exp γ)^2)
  have hs : IntegrableOn (fun θ => f t θ - 2*exp γ*f (t+1) θ) (Icc (-π) π) := (hi t).sub h1
  simp only [integral_form,← mul_div_assoc,← sub_div,← add_div]
  apply div_nonneg _ (by positivity)
  change 0 ≤ (∫ θ in Icc (-π) π, f t θ) - 2*exp γ*(∫ θ in Icc (-π) π, f (t+1) θ) +
    (exp γ)^2*(∫ θ in Icc (-π) π, f (t+2) θ)
  rw [← integral_const_mul,← integral_const_mul,← integral_sub (hi t) h1,
    ← integral_add hs h2]
  apply integral_nonneg
  intro θ
  simp only [f,Pi.zero_apply]
  generalize sin (θ/2) = x
  rw [show -4*(t+1)*x^2 = -4*t*x^2 + -4*x^2 by ring,
      show -4*(t+2)*x^2 = -4*t*x^2 + (-4*x^2 + -4*x^2) by ring,
      exp_add,exp_add,exp_add]
  convert mul_nonneg (by positivity : 0 ≤ x^2 * exp (-4*t*x^2))
    (sq_nonneg (1-exp γ*exp (-4*x^2))) using 1
  ring

end YMMassGap.SpinControl
