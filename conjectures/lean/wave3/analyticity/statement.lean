module
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
noncomputable section
namespace Wave3.Analyticity
open scoped ContDiff
open Filter Topology
/-- The round sphere S^(m+1) sits in the source space. -/
abbrev Source (m : ℕ) := ℝ × ℝ × (Fin m → ℝ)
abbrev Target (m k : ℕ) := (ℝ × ℝ) × (ℝ × (Fin m → ℝ)) × (Fin k → ℝ)
variable {m k : ℕ}
def sq (x : Source m) := x.1 ^ 2 + x.2.1 ^ 2 + ∑ i, x.2.2 i ^ 2
def sqOut (y : Target m k) :=
  y.1.1 ^ 2 + y.1.2 ^ 2 + y.2.1.1 ^ 2 + (∑ i, y.2.1.2 i ^ 2) + ∑ i, y.2.2 i ^ 2

def Automatic (m k : ℕ) : Prop :=
  ∀ F : Source m → Target m k, ContDiff ℝ ∞ F →
    (∀ x v, sqOut (fderiv ℝ F x v) = sq v) →
    (∀ x, Function.Injective (fderiv ℝ F x)) →
    ∀ c : ℝ → Source m, AnalyticAt ℝ c 0 →
      (∀ᶠ t in 𝓝 (0 : ℝ), sq (c t) = 1) → AnalyticAt ℝ (F ∘ c) 0
end Wave3.Analyticity
