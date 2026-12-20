module

public import ym_mass_gap.derived.finite_probes

/-! A single contraction between successive finite readings controls the
whole earlier sequence with the same prefix and time step. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory YMMassGap.ContinuumTarget

namespace YMMassGap.ContinuumBridge

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (S : Sector H) (v : ℕ → H)

/-- Each spectral contribution is a nonnegative exponential times a square. -/
theorem reading_step (k a n : ℕ) (q : ℝ) :
    0 ≤ reading S.U S.Ω v k (a*(n+2)) - 2*q*reading S.U S.Ω v k (a*(n+1)) +
      q^2 * reading S.U S.Ω v k (a*n) := by
  have step (x : H) :
      0 ≤ signal S.U S.Ω x (a*(n+2)) - 2*q*signal S.U S.Ω x (a*(n+1)) +
        q^2 * signal S.U S.Ω x (a*n) := by
    have hi (m : ℕ) := S.integrable (S.center x) (Nat.cast_nonneg (α := ℝ) (a*m))
    simp only [signal_inner S, S.laplace _ (Nat.cast_nonneg _)]
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub (hi _) ((hi _).const_mul _),
      ← integral_add ((hi _).sub' ((hi _).const_mul _)) ((hi _).const_mul _)]
    apply integral_nonneg
    intro p
    have h (m : ℕ) : Real.exp (-p 0 * ↑(a*(m+1))) =
        Real.exp (-p 0 * ↑(a*m)) * Real.exp (-p 0 * a) := by
      rw [← Real.exp_add]
      push_cast
      congr 1
      ring
    dsimp only [Pi.zero_apply]
    rw [h (n+1), h n]
    linarith only [mul_nonneg (Real.exp_pos (-p 0 * ↑(a*n))).le
      (sq_nonneg (Real.exp (-p 0 * a) - q))]
  simp only [reading, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun j _ => ?_
  linarith only [mul_nonneg (by unfold weight; positivity : 0 ≤ weight S.Ω v j) (step (v j))]

/-- Propagate the observed contraction backwards without dividing by the
reading, which may vanish when the prefix has no centered signal. -/
theorem reading_decay (k a n : ℕ) {q : ℝ} (hq : 0 < q)
    (h : reading S.U S.Ω v k (a*(n+1)) ≤ q * reading S.U S.Ω v k (a*n)) :
    reading S.U S.Ω v k (a*n) ≤ q^n := by
  induction n with
  | zero => simpa using reading_le S v (Or.inl rfl) k 0
  | succ n ih =>
    rw [pow_succ']
    have prev : reading S.U S.Ω v k (a*(n+1)) ≤ q * reading S.U S.Ω v k (a*n) := by
      apply le_of_mul_le_mul_left _ hq
      linarith only [reading_step S v k a n q, h]
    exact prev.trans (mul_le_mul_of_nonneg_left (ih prev) hq.le)

end YMMassGap.ContinuumBridge
