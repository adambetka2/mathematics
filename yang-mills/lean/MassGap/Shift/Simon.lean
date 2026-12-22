import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace

namespace YMMassGap.Shift.Simon

theorem exterior {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y u v : E) (hv : ⟪x,v⟫_ℝ = 0) (hu : ⟪u,y⟫_ℝ = 0)
    (sep : ⟪u,v⟫_ℝ = 0) :
    |⟪x,y⟫_ℝ| ≤ ‖x-u‖ * ‖y-v‖ := by
  simpa only [inner_sub_left, inner_sub_right, hv, hu, sep, sub_zero] using
    abs_real_inner_le_norm (x-u) (y-v)

theorem pair (a b z : ℝ) :
    2*a*b*z - (a^2+b^2)*z = -(a-b)^2*z := by ring

theorem shell {X Y b w A e : ℝ} (hA : 0 ≤ A)
    (band : Y ≤ b + w) (approx : b ≤ X/2 + e)
    (flux : w ≤ A * (X-Y)) :
    Y ≤ ((A+1/2)/(A+1))*X + e/(A+1) := by
  have hp : 0 < A+1 := by linarith
  rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ hp]
  linarith

theorem iterate (X : ℕ → ℝ) {q E : ℝ} (hq : 0 ≤ q) (n : ℕ)
    (step : ∀ i < n, X (i+1) ≤ q * X i + (1-q)*E) :
    X n ≤ q^n * (X 0-E) + E := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_left (ih (fun i hi => step i (Nat.lt_succ_of_lt hi))) hq
    rw [pow_succ]
    linarith [step n (Nat.lt_succ_self n)]

end YMMassGap.Shift.Simon

namespace YMMassGap.Shift.Simon

theorem defect {X Y b w A : ℝ} (band : Y ≤ b + w)
    (flux : w ≤ A * (X-Y)) : Y - A * (X-Y) ≤ b := by linarith

theorem reflected {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y u v : E) (hv : ⟪x,v⟫_ℝ = 0) (hu : ⟪u,y⟫_ℝ = 0)
    (sep : ⟪u,v⟫_ℝ = 0) {R : ℝ}
    (left : ‖x-u‖^2 ≤ R) (right : ‖y-v‖^2 ≤ R) :
    |⟪x,y⟫_ℝ| ≤ R := by
  refine (exterior x y u v hv hu sep).trans ?_
  nlinarith [sq_nonneg (‖x-u‖ - ‖y-v‖)]

end YMMassGap.Shift.Simon

#print axioms YMMassGap.Shift.Simon.reflected
#print axioms YMMassGap.Shift.Simon.shell
#print axioms YMMassGap.Shift.Simon.iterate
#print axioms YMMassGap.Shift.Simon.pair
#print axioms YMMassGap.Shift.Simon.defect
