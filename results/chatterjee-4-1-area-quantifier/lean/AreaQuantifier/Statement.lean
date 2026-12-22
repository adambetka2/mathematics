module
public import MassGap.Strings.Confinement
public import MassGap.PlaquetteDecay.AllBetaPositivity
public import Mathlib.Data.Matrix.Block

@[expose] public section
noncomputable section
namespace Wave3.Wilson
open YMMassGap YMMassGap.Strings YMMassGap.PlaquetteDecay MeasureTheory
open scoped Matrix
abbrev Five := Fin 2 ⊕ Fin 3
def ρ (g : SU2) : Matrix Five Five ℂ :=
  Matrix.fromBlocks (su2Mat g) 0 0 1

def trace5 (g : SU2) := (Matrix.trace (ρ g)).re

def observable (R T : ℕ) (U : ConfigZ4) :=
  trace5 (wilsonLoopHolZ4 U (0,0,0,0) (rectLoopSteps R T))

def loop (μ : ProbabilityMeasure ConfigZ4) (R T : ℕ) :=
  ∫ U, observable R T U ∂(μ : Measure ConfigZ4)

def PaddedAreaLaw : Prop :=
  ∀ β : ℝ, 0 < β → ∀ μ : ProbabilityMeasure ConfigZ4,
    IsWilson4DPeriodicLimit (2*β) μ →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ R T : ℕ, 1 ≤ R → 1 ≤ T →
        |loop μ R T| ≤ C * Real.exp (-c * (R:ℝ) * (T:ℝ))
end Wave3.Wilson
