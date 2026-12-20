import YangMills.Existence

/-! The dynamical target for four-dimensional Wilson Yang–Mills theory.
Run `CHECK_SHIFT=decay sh checks/openai_continuum.sh` for the statement audit. -/

set_option autoImplicit false
open YangMills YangMills.Wilson MeasureTheory Set

namespace YMMassGap

/-- Euclidean autocorrelation of every smeared field word applied to the vacuum.
Restricting to E > 0 removes the stationary contribution. Time is measured in
continuum units. Only the prefactor may depend on the word. -/
def PhysicalDecayAt {g : GaugeGroup} {C : WilsonFamily g}
    (T : Hierarchy C) (m : ℝ) : Prop :=
  ∀ w : List (T.labels.carrier × TestFunction),
    let μ := (T.theory.energyMomentum.diagonal (T.theory.fields.vector w).1).map time
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ, 0 < t →
      (∫ E in Ioi (0 : ℝ), Real.exp (-E * t) ∂μ) ≤ A * Real.exp (-m * t)

/-- For each group, one realizing Wilson construction, one of its continuum
refinements and one strictly positive rate shared by all words and times. -/
def PositivePhysicalDecay : Prop :=
  ∀ g : GaugeGroup, g.IsSimple →
    ∃ (B : Maxwell.Reference g) (run : Construction g), run.Realizes B ∧
      ∃ (p : ℕ → ℕ) (h : StrictMono p) (m : ℝ),
        0 < m ∧ PhysicalDecayAt (run.refine p h).hierarchy m

end YMMassGap
