module

public import ym_mass_gap.twoway.band

/-! Spectral tails on either side of one. No ordering between the two
transfer eigenvalues is imposed. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Real Polynomial Finset Filter Topology
namespace YMMassGap.TwoWay
open Windows
variable {n D j : ℕ} {h z : ℝ} {P : ℝ[X]}

def atTime (D j : ℕ) := D - 1 + D*j

lemma counts (scale : h*D = 1) (j : ℕ) :
    (↑(atTime D j + 1:ℕ):ℝ)*h = (j:ℝ)+1 ∧
    atTime D (2*j+1) = atTime D j + (atTime D j+1) := by
  have p : 0 < D := by
    by_contra! hD
    rw [Nat.eq_zero_of_le_zero hD,Nat.cast_zero,mul_zero] at scale
    exact zero_ne_one scale
  have eq (k : ℕ) : atTime D k + 1 = D*(k+1) := by
    unfold atTime
    rw [Nat.mul_succ]
    omega
  constructor
  · rw [eq]
    push_cast
    rw [mul_comm _ h,← mul_assoc,scale,one_mul]
  · have a := eq (2*j+1)
    rw [show D*(2*j+1+1) = D*(j+1) + D*(j+1) by ring, ← eq j] at a
    omega

/-- Only three ordinary macroscopic measurements and one damped early
square are used. The last term controls the backwards part of the trace. -/
theorem pointwise (hh : 0 < h) (scale : h*D = 1)
    (band : ∀ x ∈ Set.Icc (exp (-(h/4))) (exp (h/4)), gain n h ≤ (P.eval x)^2)
    (hz : 0 ≤ z) (j : ℕ) :
    z^(atTime D j) ≤ exp (-(j:ℝ)/4) * z^(atTime D 0) +
      (exp (((j:ℝ)+1)/4) / gain n h) * (P.eval z)^2 +
      exp (-((j:ℝ)+1)/4) * z^(atTime D (2*j+1)) := by
  have pg := gain_pos n h
  have lo : 0 ≤ exp (-(j:ℝ)/4) * z^(atTime D 0) := by positivity
  have mid : 0 ≤ (exp (((j:ℝ)+1)/4) / gain n h) * (P.eval z)^2 := by positivity
  have hi : 0 ≤ exp (-((j:ℝ)+1)/4) * z^(atTime D (2*j+1)) := by positivity
  obtain ⟨step,double⟩ := counts scale j
  by_cases l : z ≤ exp (-(h/4))
  · refine (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg ?_ mid) hi)
    have a := pow_le_pow_left₀ hz l (D*j)
    rw [← exp_natCast_mul,Nat.cast_mul] at a
    rw [show (D:ℝ)*j * -(h/4) = -(j:ℝ)/4 by
      linear_combination -(j:ℝ)/4 * scale] at a
    unfold atTime
    rw [pow_add,Nat.mul_zero,Nat.add_zero,mul_comm (z ^ (D-1))]
    exact mul_le_mul_of_nonneg_right a (pow_nonneg hz _)
  by_cases r : exp (h/4) ≤ z
  · apply le_add_of_nonneg_of_le (add_nonneg lo mid)
    have a := pow_le_pow_left₀ (exp_pos _).le r (atTime D j+1)
    rw [← exp_natCast_mul,show (↑(atTime D j + 1:ℕ):ℝ) * (h/4) = ((j:ℝ)+1)/4 by
      linarith only [step]] at a
    rw [double,pow_add,neg_div,exp_neg,le_inv_mul_iff₀ (exp_pos _),mul_comm (z ^ atTime D j)]
    exact mul_le_mul_of_nonneg_right a (pow_nonneg hz _)
  · apply le_add_of_le_of_nonneg _ hi
    apply le_add_of_nonneg_of_le lo
    have u := pow_le_pow_left₀ hz (le_of_not_ge r) (atTime D j)
    rw [← exp_natCast_mul] at u
    have b := band z ⟨le_of_not_ge l,le_of_not_ge r⟩
    have y := mul_le_mul_of_nonneg_left b (div_nonneg (exp_pos (((j:ℝ)+1)/4)).le pg.le)
    rw [div_mul_cancel₀ _ pg.ne'] at y
    push_cast at step
    exact u.trans ((exp_le_exp.mpr (by linarith only [step,hh])).trans y)

end YMMassGap.TwoWay
