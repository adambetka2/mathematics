module
public import AreaQuantifier.Proof
@[expose] public section
noncomputable section
namespace Wave3.Wilson
open YMMassGap YMMassGap.PlaquetteDecay MeasureTheory Filter Topology

def PaddedContinuum : Prop :=
  ∀ μ : ℝ → ProbabilityMeasure ConfigZ4,
    (∀ β, 0 < β → IsWilson4DPeriodicLimit (2*β) (μ β)) →
    ∃ (ε c : ℝ → ℝ) (d : ℝ) (round : ℝ → ℕ),
      (∀ β, 0 < β → 0 < ε β) ∧ Tendsto ε atTop (𝓝 0) ∧
      Tendsto c atTop atTop ∧ d ≠ 0 ∧
      ∀ R T : ℝ, 0 < R → 0 < T →
        Tendsto (fun β => Real.log (loop (μ β) (round (R / ε β)) (round (T / ε β))) +
          c β * (R+T) + d*R*T) atTop (𝓝 0)
end Wave3.Wilson
