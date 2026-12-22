import YangMills.Existence

set_option autoImplicit false
open YangMills YangMills.Wilson MeasureTheory Set

namespace YMMassGap

def PhysicalDecayAt {g : GaugeGroup} {C : WilsonFamily g}
    (T : Hierarchy C) (m : ℝ) : Prop :=
  ∀ w : List (T.labels.carrier × TestFunction),
    let μ := (T.theory.energyMomentum.diagonal (T.theory.fields.vector w).1).map time
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ, 0 < t →
      (∫ E in Ioi (0 : ℝ), Real.exp (-E * t) ∂μ) ≤ A * Real.exp (-m * t)

def PositivePhysicalDecay : Prop :=
  ∀ g : GaugeGroup, g.IsSimple →
    ∃ (B : Maxwell.Reference g) (run : Construction g), run.Realizes B ∧
      ∃ (p : ℕ → ℕ) (h : StrictMono p) (m : ℝ),
        0 < m ∧ PhysicalDecayAt (run.refine p h).hierarchy m

end YMMassGap
