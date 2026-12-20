module

public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Leading radial models for a fixed scalar patch and its derivative

The final section of ym/notes/wightman/stress-packing.md specifies two
leading radial weights and an angular weight proportional to the squared
direction cosine. These are exact computations for those weights. They
do not assert convergence of the original Fourier averages.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Real Set
namespace YMMassGap.PackingMoments

def angular := (∫ x : ℝ in (-1)..1, x^4) / (∫ x : ℝ in (-1)..1, x^2)

theorem direction : angular = 3/5 := by
  unfold angular
  rw [integral_pow, integral_pow]
  norm_num

def linear (j : ℕ) (t : ℝ) := ∫ r : ℝ in Ioi 0, r^j * exp (-t*r)

private theorem gamma_linear (j : ℕ) {t : ℝ} (ht : 0 < t) :
    linear j t = (j.factorial : ℝ) / t^(j+1) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := j) (b := t)
    (by norm_num) (by linarith [(Nat.cast_nonneg (α := ℝ) j)]) ht
  simp only [rpow_one, rpow_natCast, div_one, Real.rpow_neg ht.le, ← Nat.cast_add_one,
    mul_one] at h
  unfold linear
  rw [h, Nat.cast_add_one, Gamma_nat_eq_factorial]
  ring

/-- Under the massless weight r⁷ exp(-t r) the scalar insertion is 2r,
and the derivative insertion is 2r³ times the angular factor. -/
theorem massless {t : ℝ} (ht : 0 < t) :
    2 * linear 8 t / linear 7 t = 16/t ∧
    2 * angular * linear 10 t / linear 7 t = 864/t^3 := by
  rw [gamma_linear _ ht, gamma_linear _ ht, gamma_linear _ ht, direction]
  norm_num [Nat.factorial]
  constructor <;> field_simp <;> ring

def quadratic (j : ℕ) (b : ℝ) := ∫ r : ℝ in Ioi 0, r^j * exp (-b*r^2)

private theorem gamma_quadratic (j : ℕ) {b : ℝ} (hb : 0 < b) :
    quadratic j b = b^(-((j:ℝ)+1)/2) * (1/2) * Gamma (((j:ℝ)+1)/2) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := j) (b := b)
    (by norm_num) (by linarith [(Nat.cast_nonneg (α := ℝ) j)]) hb
  simpa only [Real.rpow_two, rpow_natCast, quadratic] using h

/-- Under the massive weight r⁸ exp(-t r²/(2μ)) the leading scalar
insertion is constant 2μ. Taking a spatial derivative adds r² times
the angular factor. -/
theorem massive {t μ : ℝ} (ht : 0 < t) (hm : 0 < μ) :
    let b := t/(2*μ)
    2*μ * quadratic 8 b / quadratic 8 b = 2*μ ∧
    2*μ * angular * quadratic 10 b / quadratic 8 b = 54*μ^2/(5*t) := by
  let b := t/(2*μ)
  have hb : 0 < b := by unfold b; positivity
  have hp : 0 < quadratic 8 b := by
    rw [gamma_quadratic _ hb]
    exact mul_pos (by positivity) (Gamma_pos_of_pos (by positivity))
  have ratio : quadratic 10 b = quadratic 8 b * (9/2) * b⁻¹ := by
    rw [gamma_quadratic _ hb, gamma_quadratic _ hb]
    norm_num
    rw [show (11:ℝ)/2 = 9/2+1 by norm_num, Gamma_add_one (by norm_num : (9:ℝ)/2 ≠ 0),
      neg_add, rpow_add hb, rpow_neg_one]
    ring
  dsimp only
  rw [direction, ratio]
  change 2*μ * quadratic 8 b / quadratic 8 b = 2*μ ∧
    2*μ * (3/5) * (quadratic 8 b * (9/2) * b⁻¹) / quadratic 8 b = 54*μ^2/(5*t)
  constructor
  · exact mul_div_cancel_right₀ _ hp.ne'
  · field_simp
    unfold b
    field_simp
    ring

end YMMassGap.PackingMoments
