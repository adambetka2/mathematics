module
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
@[expose] public section
noncomputable section
namespace Wave3

def EntirePowers : Prop :=
  ∀ p : ℕ, 2 ≤ p → ∃ (m : ℕ) (f : Fin m → ℂ × ℂ → ℂ),
    (∀ i, Differentiable ℂ (f i)) ∧
    ∀ x v : ℂ × ℂ, ∑ i, (fderiv ℂ (f i) x v) ^ p = x.1 * v.2 ^ p
end Wave3
