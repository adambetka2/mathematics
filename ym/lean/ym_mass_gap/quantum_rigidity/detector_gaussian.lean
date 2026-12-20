module

public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# The detector-weighted Gaussian ratio

The Gaussian retest in ym/notes/wightman/detector-coupling.md uses the
product of two standard normal densities, biased by the first square.
Substitution at fixed x contributes |x|, giving a third absolute moment.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped ENNReal
open MeasureTheory Real Set
namespace YMMassGap.DetectorGaussian

private def joint (x y : ℝ) :=
  x^2 * (exp (-(x^2)/2) * exp (-(y^2)/2) / (2*π))

private theorem moment {b : ℝ} (hb : 0 < b) :
    (∫ x : ℝ, |x|^3 * exp (-b * |x|^2)) = 1 / b^2 := by
  rw [integral_comp_abs (f := fun x => x^3 * exp (-b * x^2))]
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 3)
    (by norm_num) (by norm_num) hb
  rw [show -((3:ℝ)+1)/2 = -((2:ℕ):ℝ) by norm_num,
    show ((3:ℝ)+1)/2 = ((1:ℕ):ℝ)+1 by norm_num, Gamma_nat_eq_factorial,
    Real.rpow_neg hb.le, Real.rpow_natCast] at h
  norm_num at h
  simp only [neg_mul]
  rw [h]
  ring

private theorem marginal (z : ℝ) :
    (∫⁻ x : ℝ, ENNReal.ofReal (|x| * joint x (x*z))) =
      ENNReal.ofReal (2/(π * (1+z^2)^2)) := by
  have h : (∫ x : ℝ, |x| * joint x (x*z)) = 2/(π * (1+z^2)^2) := by
    have e (x : ℝ) : |x| * joint x (x*z) =
        (|x|^3 * exp (-((1+z^2)/2) * |x|^2)) / (2*π) := by
      unfold joint
      rw [← exp_add, pow_succ |x| 2, sq_abs,
        show -(x^2)/2 + -((x*z)^2)/2 = -((1+z^2)/2) * x^2 by ring]
      ring
    simp_rw [e]
    rw [integral_div, moment (by positivity)]
    field_simp
  have hi := Integrable.of_integral_ne_zero (show (∫ x : ℝ, |x| * joint x (x*z)) ≠ 0 by
    rw [h]; positivity)
  rw [← ofReal_integral_eq_lintegral_ofReal hi, h]
  exact Filter.Eventually.of_forall fun x => by
    change 0 ≤ |x| * joint x (x*z)
    unfold joint
    positivity

private theorem scale (x : ℝ) (hx : x ≠ 0) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ y : ℝ, g (y/x)) = ∫⁻ z : ℝ, ENNReal.ofReal |x| * g z := by
  simp_rw [div_eq_inv_mul]
  rw [← lintegral_map (g := fun y : ℝ => x⁻¹ * y) hg (by fun_prop),
    lintegral_const_mul _ hg]
  have h := Measure.map_addHaar_smul (volume : Measure ℝ) (inv_ne_zero hx)
  simp only [smul_eq_mul, Module.finrank_self, pow_one, inv_inv] at h
  rw [h, lintegral_smul_measure, smul_eq_mul]

/-- The probability of any measurable ratio event under the X²-biased
independent standard Gaussian law. The zero denominator contributes zero. -/
theorem ratio_law (s : Set ℝ) (hs : MeasurableSet s) :
    (∫⁻ x : ℝ, ∫⁻ y : ℝ, s.indicator (fun _ => ENNReal.ofReal
      (x^2 * (exp (-(x^2)/2) * exp (-(y^2)/2) / (2*π)))) (y/x)) =
    ∫⁻ z in s, ENNReal.ofReal (2/(π * (1+z^2)^2)) := by
  classical
  let F (x z : ℝ) := ENNReal.ofReal (|x| * joint x (x*z))
  have hm : Measurable (Function.uncurry (fun x => s.indicator (F x))) := by
    change Measurable ((Prod.snd ⁻¹' s).indicator (fun p : ℝ × ℝ => F p.1 p.2))
    unfold F joint
    exact Measurable.indicator (by fun_prop) (measurable_snd hs)
  trans ∫⁻ x : ℝ, ∫⁻ z : ℝ, s.indicator (F x) z
  · apply lintegral_congr
    intro x
    by_cases hx : x = 0
    · simp [hx, F, joint, Set.indicator_apply]
    let g (z : ℝ) := ENNReal.ofReal (joint x (x*z))
    have hg : Measurable g := by unfold g joint; fun_prop
    rw [show (fun z => s.indicator (F x) z) =
        (fun z => ENNReal.ofReal |x| * s.indicator g z) by
          ext z
          by_cases hz : z ∈ s <;>
            simp [hz, F, g],
        ← scale x hx _ (hg.indicator hs)]
    apply lintegral_congr
    intro y
    by_cases hy : y/x ∈ s <;> simp [hy, g, mul_div_cancel₀ _ hx, joint]
  · rw [lintegral_lintegral_swap hm.aemeasurable, ← lintegral_indicator hs]
    apply lintegral_congr
    intro z
    by_cases hz : z ∈ s
    · simp only [indicator_of_mem hz]
      exact marginal z
    · simp [hz]

end YMMassGap.DetectorGaussian
