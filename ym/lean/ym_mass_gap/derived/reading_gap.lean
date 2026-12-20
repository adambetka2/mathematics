module

public import ym_mass_gap.derived.finite_probes

/-! A gap gives a single contraction step for every finite prefix of probes. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory YMMassGap.ContinuumTarget
namespace YMMassGap.ContinuumBridge

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (S : Sector H) (v : ℕ → H)

/-- Apply the spectral lower bound to the additional time interval alone. -/
theorem reading_of_gap (k a n : ℕ) {d : ℝ} (h : S.HasGap d) :
    reading S.U S.Ω v k (a*(n+1)) ≤ Real.exp (-d * a) * reading S.U S.Ω v k (a*n) := by
  rw [reading, reading, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_left_comm (Real.exp _)]
  refine mul_le_mul_of_nonneg_left ?_ (by unfold weight; positivity)
  rw [signal_inner, signal_inner, S.laplace _ (Nat.cast_nonneg _), S.laplace _ (Nat.cast_nonneg _),
    ← integral_const_mul]
  refine integral_mono_ae (S.integrable _ (Nat.cast_nonneg _))
    ((S.integrable _ (Nat.cast_nonneg _)).const_mul _) ?_
  filter_upwards [h.2 _ (S.centered (v j))] with p hp
  rw [← Real.exp_add, Real.exp_le_exp, Nat.mul_succ, Nat.cast_add, mul_add, add_comm]
  exact add_le_add_left (mul_le_mul_of_nonneg_right (neg_le_neg hp) (Nat.cast_nonneg a)) _

theorem half_step {d : ℝ} (hd : 0 < d) :
    ∃ a : ℕ, 0 < a ∧ Real.exp (-d * a) < 1 / 2 := by
  obtain ⟨a, ha⟩ := exists_nat_gt (Real.log 2 / d)
  have ha0 := (div_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2)) hd).trans ha
  have bound : Real.exp (-d * a) < 1 / 2 := by
    rw [neg_mul, Real.exp_neg, one_div, inv_lt_inv₀ (Real.exp_pos _) (by norm_num),
      ← Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 2), mul_comm d]
    exact (div_lt_iff₀ hd).mp ha
  exact ⟨a, Nat.cast_pos.mp ha0, bound⟩

/-- A common integer time step halves all prefix readings, including zero ones. -/
theorem reading_half {d : ℝ} (h : S.HasGap d) :
    ∃ a : ℕ, 0 < a ∧ ∀ k n : ℕ,
      reading S.U S.Ω v k (a*(n+1)) ≤ (1/2 : ℝ) * reading S.U S.Ω v k (a*n) := by
  obtain ⟨a, ha, bound⟩ := half_step h.1
  exact ⟨a, ha, fun k n => (reading_of_gap S v k a n h).trans
    (mul_le_mul_of_nonneg_right bound.le (reading_nonneg S v k (a*n)))⟩

end YMMassGap.ContinuumBridge
