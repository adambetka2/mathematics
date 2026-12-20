module
public import ym_mass_gap.strings.casimir
@[expose] public section
noncomputable section
namespace Wave3.Casimir
open YMMassGap.Strings MeasureTheory Filter Topology Real

def correlation (ρ : Measure ℝ) (t : ℝ) := ∫ s, exp (-t*s) ∂ρ

def measured (F : ConfiningSUNFamily) (N : ℕ) (h : 2 ≤ N) (t : ℝ) :=
  (log (correlation (F.ρScalar N h) t))^2 / (-log |F.W N h t t|) *
    casimirRatio (suNCasimir N h)

def CommonLimit (F : ConfiningSUNFamily) : Prop :=
  ∃ c : ℝ, ∀ N h, Tendsto (measured F N h) atTop (𝓝 c)
end Wave3.Casimir
