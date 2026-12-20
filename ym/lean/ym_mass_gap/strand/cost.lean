module

public import ym_mass_gap.strand.polarity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-! A quantitative lower bound after column integration. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Real Set
namespace YMMassGap.Strand

/-- Weight from the four-dimensional ball integral when the local
exponent is at most k. -/
theorem ball {k : ℝ} (hk : 0 ≤ k) :
    1/(4+k) ≤ ∫ t : ℝ in 0..1, t^3 * exp (k*(t-1)) := by
  let f (t : ℝ) := t^4 * exp (k*(t-1))
  let g (t : ℝ) := (4*t^3+k*t^4)*exp (k*(t-1))
  have dg (t : ℝ) : HasDerivAt f (g t) t := by
    unfold f g
    convert ((hasDerivAt_id' t).pow 4).mul
      (((hasDerivAt_id' t).sub_const 1).const_mul k).exp using 1
    norm_num
    ring
  have ig : IntervalIntegrable g volume 0 1 := by
    apply Continuous.intervalIntegrable; unfold g; fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dg t) ig
  simp [f] at h
  rw [div_le_iff₀' (by positivity : 0 < 4+k),← intervalIntegral.integral_const_mul]
  refine le_trans h.ge (intervalIntegral.integral_mono_on zero_le_one ig ?_ ?_)
  · apply Continuous.intervalIntegrable; fun_prop
  intro t ht
  have le : t^4 ≤ t^3 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg ht.1 _) ht.2
  unfold g
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (exp_pos _).le

/-- An angle is parameterized by its cosine. Singular coordinates at
the endpoints cost no differentiability hypothesis there. -/
theorem angular {F : ℝ → ℝ} {a : ℝ} (c : ContinuousOn F (Icc (-1) 1))
    (d : DifferentiableOn ℝ F (Ioo (-1) 1))
    (slope : ∀ t ∈ Ioo (-1:ℝ) 1, a ≤ deriv F t) {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    a*(1-x) ≤ F 1 - F x := by
  apply (convex_Icc (-1:ℝ) 1).mul_sub_le_image_sub_of_le_deriv c _ _ x hx
    1 (by constructor <;> norm_num) hx.2
  · rw [interior_Icc]; exact d
  · rw [interior_Icc]; exact slope

/-- The two sources of classical cost are staple disagreement A
and temporal rotation B. Averaging one staple choice at each site
bounds the optimal classical energy E. -/
theorem floor {b E A B Δ : ℝ} (hb : 1 ≤ b) (ha : 0 ≤ A) (hn : 0 ≤ B)
    (test : E ≤ 3*A/8+B/16)
    (comparison : b^2/(2*(4+6*b))*A + b^3/(4+6*b)^2*B ≤ Δ) :
    2*b/15*E ≤ Δ := by
  have hp : 0 < b := by linarith
  have u : b/20 ≤ b^2/(2*(4+6*b)) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have v : b/100 ≤ b^3/(4+6*b)^2 := by
    rw [le_div_iff₀ (by positivity)]
    have h : (4+6*b)^2 ≤ (10*b)^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    linarith only [mul_le_mul_of_nonneg_left h hp.le]
  linarith only [mul_le_mul_of_nonneg_right u ha, mul_le_mul_of_nonneg_right v hn,
    mul_le_mul_of_nonneg_left test hp.le, comparison, mul_nonneg hp.le hn]

end YMMassGap.Strand
