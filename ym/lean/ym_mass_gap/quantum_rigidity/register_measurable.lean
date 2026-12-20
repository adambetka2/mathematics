module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
Arbitrary randomized decisions in the hidden-shift experiment (shift-bits.md §1).
Use the full observed sample as one point in a measurable space. Its
two densities may vanish. Measurable randomization cannot lower the
likelihood test's error. We also extract the explicit 1/8 sample thresholds.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real Filter
namespace YMMassGap.RegisterMeasurable

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p q : X → ℝ}

def Rule (r : X → ℝ) := Measurable r ∧ ∀ x, r x ∈ Icc (0:ℝ) 1

def error (μ : Measure X) (p q r : X → ℝ) :=
  (∫ x, r x * p x + (1-r x) * q x ∂μ) / 2

theorem randomized (pm : Measurable p) (qm : Measurable q)
    (pi : Integrable p μ) (qi : Integrable q μ) :
    IsLeast {e | ∃ r : X → ℝ, Rule r ∧ error μ p q r = e}
      ((∫ x, min (p x) (q x) ∂μ)/2) := by
  classical
  constructor
  · let r := {x | p x ≤ q x}.indicator (fun _ => (1:ℝ))
    refine ⟨r, ⟨measurable_const.indicator (measurableSet_le pm qm), ?_⟩, ?_⟩
    · intro x
      by_cases h : p x ≤ q x <;> simp [r, h]
    · unfold error
      congr 1
      apply integral_congr_ae
      filter_upwards with x
      by_cases h : p x ≤ q x
      · simp [r, h]
      · simp [r, h, min_eq_right (not_le.mp h).le]
  · rintro e ⟨r,⟨mr,hr⟩,rfl⟩
    have mulInt (f g : X → ℝ) (hf : Measurable f) (hg : Integrable g μ)
        (b : ∀ x, f x ∈ Icc (0:ℝ) 1) : Integrable (fun x => f x * g x) μ := by
      apply hg.norm.mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
      filter_upwards with x
      rw [Pi.mul_apply, norm_mul, Real.norm_of_nonneg (b x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (b x).2
    have i := mulInt r p mr pi hr
    have j := mulInt (fun x => 1-r x) q (measurable_const.sub mr) qi
      (fun x => ⟨sub_nonneg.mpr (hr x).2,sub_le_self _ (hr x).1⟩)
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply integral_mono (pi.inf qi) (i.add j)
    intro x
    change min (p x) (q x) ≤ r x * p x + (1-r x) * q x
    have a := mul_le_mul_of_nonneg_left (min_le_left (p x) (q x)) (hr x).1
    have b := mul_le_mul_of_nonneg_left (min_le_right (p x) (q x)) (sub_nonneg.mpr (hr x).2)
    linarith

theorem necessary {d e : ℝ} (m : ℕ) (hd : 0 < d)
    (low : (1-m*d)/4 ≤ e) (win : e < 1/8) : 1/(2*d) < m := by
  rw [div_lt_iff₀ (by positivity)]
  linarith

theorem sufficient {d e : ℝ} (m : ℕ) (hd : 0 < d)
    (high : e ≤ exp (-(m*d/2))/2) (many : 2*log 4/d < m) : e < 1/8 := by
  rw [div_lt_iff₀ hd] at many
  have a : exp (-(m*d/2)) < exp (-log 4) := exp_lt_exp.mpr (by linarith)
  rw [exp_neg (log 4), exp_log (by norm_num)] at a
  linarith

theorem zero_cost (pm : Measurable p) (qm : Measurable q)
    (pi : Integrable p μ) (qi : Integrable q μ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (one : ∫ x, p x ∂μ = 1) (two : ∫ x, q x ∂μ = 1)
    (cost : 2 * (1 - ∫ x, √(p x) * √(q x) ∂μ) = 0) : p =ᵐ[μ] q := by
  have ci : Integrable (fun x => √(p x) * √(q x)) μ := by
    apply (pi.add qi).mono' (pm.sqrt.mul qm.sqrt).aestronglyMeasurable
    filter_upwards with x
    rw [Pi.mul_apply, Real.norm_of_nonneg (by positivity : 0 ≤ √(p x) * √(q x)), Pi.add_apply]
    nlinarith [sq_nonneg (√(p x) - √(q x)), Real.sq_sqrt (hp x), Real.sq_sqrt (hq x),
      hp x, hq x]
  have z : (∫ x, (√(p x) - √(q x))^2 ∂μ) = 0 := by
    have e (x : X) : (√(p x) - √(q x))^2 =
        p x + q x - 2 * (√(p x) * √(q x)) := by
      nlinarith [Real.sq_sqrt (hp x), Real.sq_sqrt (hq x)]
    simp_rw [e]
    rw [integral_sub (f := fun x => p x + q x) (pi.add qi) (ci.const_mul 2),
      integral_add pi qi, integral_const_mul, one, two]
    linarith
  have i : Integrable (fun x => (√(p x) - √(q x))^2) μ := by
    apply (pi.add qi).mono' (by fun_prop)
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
    nlinarith [Real.sq_sqrt (hp x), Real.sq_sqrt (hq x),
      mul_nonneg (Real.sqrt_nonneg (p x)) (Real.sqrt_nonneg (q x))]
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) i).mp z] with x hx
  have h := sub_eq_zero.mp (sq_eq_zero_iff.mp (show (√(p x) - √(q x))^2 = 0 from hx))
  exact (Real.sq_sqrt (hp x)).symm.trans ((congrArg (· ^ 2) h).trans (Real.sq_sqrt (hq x)))

end YMMassGap.RegisterMeasurable
