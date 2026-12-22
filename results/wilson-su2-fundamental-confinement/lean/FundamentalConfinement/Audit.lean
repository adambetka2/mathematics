import FundamentalConfinement.Proof
open Wave3.Center Wave3.Area YMMassGap YMMassGap.Strings YMMassGap.Infrared Filter

example (β : ℝ) : ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧ ∀ μ, DLR β μ →
    ∀ R T : ℕ, 1 ≤ R → |mean μ (rectWilsonLoopZ4 R T)| ≤ b^T := time_decay β

example (β a : ℝ) (ha : 0 < a)
    (h : ∀ᶠ R : ℕ in atTop, ∀ U, qnorm (bias β R U) ≤ Real.exp (-a * R)) :
    ∃ c : ℝ, 0 < c ∧ ∀ μ, DLR β μ → ∀ R T : ℕ, 1 ≤ R → 1 ≤ T →
      |mean μ (rectWilsonLoopZ4 R T)| ≤ Real.exp (-c * R * T) :=
  screening_area ⟨a,ha,h⟩

#print axioms Wave3.Area.power_bound
#print axioms Wave3.Area.time_decay
#print axioms Wave3.Area.screening_area
