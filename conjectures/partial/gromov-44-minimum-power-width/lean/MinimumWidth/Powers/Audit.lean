import MinimumWidth.Powers.Classification

open Wave3.Width.Powers
open scoped ContDiff

example (p q : ℕ) :
    ((∃ H : ℝ × ℝ → Fin q → ℝ, ContDiff ℝ ∞ H ∧ ∀ x y u v : ℝ,
      ∑ i, (fderiv ℝ H (x,y) (u,v) i)^p = y*u^p) ↔ 3 ≤ p ∧ Odd p ∧ p+2 ≤ q) ∧
    ((∃ H : ℝ × ℝ → Fin q → ℝ, AnalyticOnNhd ℝ H Set.univ ∧ ∀ x y u v : ℝ,
      ∑ i, (fderiv ℝ H (x,y) (u,v) i)^p = y*u^p) ↔ 3 ≤ p ∧ Odd p ∧ p+2 ≤ q) :=
  question44 p q

#print axioms Wave3.Width.Powers.question44
#print axioms Wave3.Width.Powers.literal_squares
#print axioms Wave3.Width.Powers.minimum_smooth
#print axioms Wave3.Width.Powers.minimum_analytic
#print axioms Wave3.Width.Powers.analytic_minimal
