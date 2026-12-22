module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace YMMassGap.Overlap

theorem derivative (q : ℕ → ℝ) {b K : ℝ} (hb : 0 ≤ b) (hk : 0 ≤ K)
    (step : ∀ i, q (i+1) ≤ K*b*q i) (n : ℕ) :
    q n ≤ K^n*b^n*q 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (step n).trans ((mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ K*b)).trans ?_)
    rw [pow_succ,pow_succ]
    exact le_of_eq (by ring)

theorem jets (N : ℕ) (price coeff : ℕ → ℝ) {b Q : ℝ} (hb : 0 < b)
    (bound : ∀ n < N, price n ≤ coeff n*b^n*Q) :
    b*(∑ n ∈ range N, price n/b^(n+1)) ≤ (∑ n ∈ range N, coeff n)*Q := by
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro n hn
  rw [pow_succ]
  have h := bound n (mem_range.mp hn)
  field_simp
  linarith

theorem divergence {loss Q K b A : ℝ} (hl : 0 ≤ loss) (hq : 0 ≤ Q)
    (hk : 0 ≤ K) (hb : 0 ≤ b) (cs : Q^2 ≤ loss*A) (price : A ≤ K*b*Q) :
    Q ≤ K*(b*loss) := by
  rcases hq.eq_or_lt with h|h
  · rw [← h]; positivity
  apply le_of_mul_le_mul_right _ h
  linarith only [cs,mul_le_mul_of_nonneg_left price hl]

theorem angular_floor {b l m U : ℝ} (hb : 1 ≤ b) (hl : 0 ≤ l)
    (pack : l ≤ 13*m) (loss : 3*m ≤ (6*b+4+4*m)*U) (hu : 0 ≤ U) :
    3*l ≤ (130*b+4*l)*U := by
  rcases le_total U (3/4) with a|a
  · linarith only [loss,mul_nonneg (sub_nonneg.mpr pack) (sub_nonneg.mpr a),
      mul_nonneg (sub_nonneg.mpr hb) hu]
  · nlinarith only [mul_le_mul_of_nonneg_left a hl, mul_nonneg (by linarith : 0 ≤ b) hu]

theorem loop_pressure {b l U : ℝ} (hb : 0 ≤ b) (hl : 0 ≤ l)
    (short : l ≤ b) (hu : 0 ≤ U) (low : 3*l ≤ (130*b+4*l)*U) :
    l^2 ≤ 45*b*(l*U) := by
  have a : l ≤ 45*b*U := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left a hl]

end YMMassGap.Overlap
