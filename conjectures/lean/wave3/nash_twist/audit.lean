import wave3.nash_twist.proof

open Finset
-- Recover the cubic contractions in the source explicitly.
example : ∃ (m : ℕ) (e : Fin m → ℂ → ℂ),
    (∀ i, Differentiable ℂ (e i)) ∧ ∀ x : ℂ,
      (∑ i, e i x ^ 3) = 1 ∧ (∑ i, deriv (e i) x ^ 3) = 1 ∧
      (∑ i, e i x ^ 2 * deriv (e i) x) = 0 := by
  obtain ⟨m,e,he,h⟩ := Wave3.gromov60 3 (by decide)
  refine ⟨m,e,he,fun x => ⟨by simpa using h x 1 0, by simpa using h x 0 1, ?_⟩⟩
  have hd : (∑ i, deriv (e i) x ^ 3) = 1 := by simpa using h x 0 1
  calc
    _ = ∑ i, ((1 * e i x + 1 * deriv (e i) x)^3 -
              (1 * e i x + (-1) * deriv (e i) x)^3 - 2 * deriv (e i) x^3) / 6 := by
                apply sum_congr rfl; intros; ring
    _ = 0 := by
      rw [← sum_div, sum_sub_distrib, sum_sub_distrib, ← mul_sum, h, h, hd]
      ring

#print axioms Wave3.gromov60
#print axioms Wave3.Twist.polynomial_twist
