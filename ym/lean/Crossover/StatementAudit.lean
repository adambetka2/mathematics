import Crossover

open YMMassGap
open scoped RealInnerProductSpace

example (S : ContinuousOSSystem) {b μ g c : ℝ} (hb : 0 < b) (hμ : 0 < μ)
    (hg : 0 < g) (hc : 0 < c) :
    Nonempty (UniformRGCrossover4D S b μ g c) ↔
      HasContinuousGap (osContSemigroup S) (osContVac S) (c * lambdaYM b μ g) :=
  Sampling.crossover_iff S hb hμ hg hc

example : ∃ S : ContinuousOSSystem, (∀ Δ : ℝ, 0 < Δ →
     HasContinuousGap (osContSemigroup S) (osContVac S) Δ) ∧
     (∀ b μ g c : ℝ, 0 < b → 0 < μ → 0 < g → 0 < c →
       Nonempty (UniformRGCrossover4D S b μ g c)) ∧
     ∃ v, inner ℝ v (osContVac S) = 0 ∧ ‖v‖ = 1 ∧
       (∀ t : ℝ, 0 < t → osContSemigroup S t v = 0) ∧
       ¬ ContinuousWithinAt (fun t => osContSemigroup S t v) (Set.Ici 0) 0 :=
  ⟨Sampling.abrupt, fun _ => Sampling.abrupt_gap, fun _ _ _ _ => Sampling.abrupt_crossover,
    Sampling.abrupt_excitation⟩
