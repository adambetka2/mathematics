module

public import HigherOrderPDE.Waring.Cone.Line
public import Mathlib.Analysis.Calculus.ContDiff.Defs

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Wave3.Width.Powers

open scoped ContDiff

def Represents {q : ℕ} (p : ℕ) (H : ℝ × ℝ → Fin q → ℝ) : Prop :=
  ∀ x y u v : ℝ, ∑ i, (fderiv ℝ H (x, y) (u, v) i) ^ p = y * u ^ p

def Smooth (p q : ℕ) : Prop :=
  ∃ H : ℝ × ℝ → Fin q → ℝ, ContDiff ℝ ∞ H ∧ Represents p H

def Analytic (p q : ℕ) : Prop :=
  ∃ H : ℝ × ℝ → Fin q → ℝ, AnalyticOnNhd ℝ H Set.univ ∧ Represents p H

def Question44 : Prop :=
  ∀ p q : ℕ, (Smooth p q ↔ 3 ≤ p ∧ Odd p ∧ p + 2 ≤ q) ∧
    (Analytic p q ↔ 3 ≤ p ∧ Odd p ∧ p + 2 ≤ q)

def LiteralSquares : Prop :=
  ∀ (p q : ℕ) (H : ℝ × ℝ → Fin q → ℝ),
    ¬∀ x y u v : ℝ, ∑ i, (fderiv ℝ H (x,y) (u,v) i) ^ 2 = y * u ^ p

end Wave3.Width.Powers
end
