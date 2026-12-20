import ShiftStress
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
Radial lower bound on the stress cost. The boost identity for the phase
measure and differentiation of its Laplace integral are explicit inputs.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open Real Set MeasureTheory
namespace YMMassGap.Shift.OpenAI.Radial

/-- Spherical averages with the common factor two removed. -/
def weight (r : ℝ) := if r = 0 then 0 else 1 - sin r / r
def radial (r : ℝ) := 1 - cos r - weight r

theorem angular {r : ℝ} (h : 0 ≤ r) :
    0 ≤ weight r ∧ (2-r)*weight r ≤ radial r := by
  obtain h|h := h.eq_or_lt
  · subst r; simp [weight,radial]
  have w : weight r = (r - sin r)/r := by
    rw [weight, ite_eq_right h.ne', sub_div, div_self h.ne']
  have p : 0 ≤ weight r := w.symm ▸ div_nonneg (sub_nonneg.mpr (sin_le h.le)) h.le
  refine ⟨p,?_⟩
  unfold radial
  by_cases b : r ≤ 3
  · have u : weight r ≤ r^2/6 := by
      rw [w,div_le_iff₀ h]
      linarith only [sin_ge_sub_cube h.le]
    have c : cos r = 1 - 2 * sin (r/2)^2 := by
      have a := cos_two_mul' (r/2)
      rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at a
      linarith only [a, sin_sq_add_cos_sq (r/2)]
    have l := mul_le_mul_of_nonneg_left (sin_ge_sub_cube (show 0 ≤ r/2 by positivity)) h.le
    rw [c]
    linarith only [sq_nonneg (sin (r/2) - r/2), l,
      mul_le_mul_of_nonneg_left u (sub_nonneg.mpr b),
      mul_nonneg (by positivity : 0 ≤ r^3) (by linarith : 0 ≤ 4-r)]
  · linarith only [cos_le_one r, mul_nonneg (by linarith : 0 ≤ r-3) p]

/-- The factor 7 comes from three spatial derivatives and four tensor indices.
The measure in this statement already contains the Laplace weight. -/
theorem cost {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {E r : X → ℝ} {t : ℝ} (ht : 0 < t)
    (cone : ∀ x, 0 ≤ r x ∧ r x ≤ E x)
    (w : Integrable (fun x => weight (r x)) μ)
    (e : Integrable (fun x => E x * weight (r x)) μ)
    (z : Integrable (fun x => (t * (r x)^2 / E x + (r x)^2 / (E x)^2 - 7) *
        weight (r x) - radial (r x)) μ)
    (boost : (∫ x, (t * (r x)^2 / E x + (r x)^2 / (E x)^2 - 7) *
        weight (r x) - radial (r x) ∂μ) = 0) :
    8 * (∫ x, weight (r x) ∂μ) ≤ (t+1) * (∫ x, E x * weight (r x) ∂μ) := by
  rw [← integral_const_mul, ← integral_const_mul, ← add_zero (∫ _, _ ∂μ), ← boost,
    ← integral_add (w.const_mul 8) z]
  apply integral_mono ((w.const_mul 8).add z) (e.const_mul _)
  intro x
  obtain ⟨hr,he⟩ := cone x
  obtain ⟨hw,ha⟩ := angular hr
  have hn := hr.trans he
  have f : t * r x ^ 2 / E x ≤ t * E x := by
    rcases hn.eq_or_lt with h|h
    · simp [← h]
    rw [div_le_iff₀ h, mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr he 2) ht.le
  have g : r x ^ 2 / E x ^ 2 ≤ 1 := div_le_one_of_le₀ (pow_le_pow_left₀ hr he 2) (sq_nonneg _)
  dsimp only [Pi.add_apply]
  linarith only [ha, mul_le_mul_of_nonneg_right he hw,
    mul_le_mul_of_nonneg_right f hw,mul_le_mul_of_nonneg_right g hw]

theorem power {D d : ℝ → ℝ} (reg : ∀ t, 0 < t → HasDerivAt D (d t) t)
    (budget : ∀ t, 0 < t → 8 * D t ≤ (t+1) * -d t) :
    AntitoneOn (fun t => (t+1)^8 * D t) (Ioi 0) := by
  have g (t : ℝ) (h : 0 < t) :
      HasDerivAt (fun x => (x+1)^8 * D x) ((t+1)^7 * (8*D t + (t+1)*d t)) t := by
    convert (((hasDerivAt_id' t).add_const 1).pow 8).mul (reg t h) using 1
    norm_num
    ring
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _)
    (fun t ht => (g t ht).continuousAt.continuousWithinAt)
    (f':=fun t => (t+1)^7 * (8*D t + (t+1)*d t))
    (fun t ht => (g t (interior_subset ht)).hasDerivWithinAt) ?_
  intro t ht
  have h : 0 < t := interior_subset ht
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith only [budget t h])

end YMMassGap.Shift.OpenAI.Radial

#print axioms YMMassGap.Shift.OpenAI.Radial.angular
#print axioms YMMassGap.Shift.OpenAI.Radial.cost
#print axioms YMMassGap.Shift.OpenAI.Radial.power
