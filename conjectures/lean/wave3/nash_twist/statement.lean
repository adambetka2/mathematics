module
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
@[expose] public section
noncomputable section
namespace Wave3
def EntireTwist : Prop :=
  ∀ p : ℕ, 2 ≤ p → ∃ (m : ℕ) (e : Fin m → ℂ → ℂ),
    (∀ i, Differentiable ℂ (e i)) ∧ ∀ x u v : ℂ,
      ∑ i, (u * e i x + v * deriv (e i) x) ^ p = u ^ p + v ^ p
end Wave3
