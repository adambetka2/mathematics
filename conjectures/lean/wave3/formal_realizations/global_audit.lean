import wave3.formal_realizations.global
open Wave3.Formal Wave3.Global HigherOrderPDE Gromov.Targets
open scoped ContDiff Manifold
variable {n p : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
  [IsManifold 𝓘(ℝ,R n) ∞ M] [T2Space M] [SecondCountableTopology M]
local notation "I" => 𝓘(ℝ,R n)

example (hn : 0 < n) (ho : Odd p) :
    ∃ z : Fin ((n+p-1).choose p+n) → M → ℝ, (∀ i, ContMDiff I 𝓘(ℝ) ∞ (z i)) ∧
    ∀ g : TM I M → ℝ, ContinuousTensor p g →
    ∃ c : Fin ((n+p-1).choose p+n) → M → ℝ, (∀ i, Continuous (c i)) ∧
      ∀ x : M, ∀ v : TangentSpace I x,
        (∑ i, (c i x * mvfderiv I (z i) x v)^p) = g ⟨x,v⟩ := by
  obtain ⟨z,hz,h⟩ := manifold (M := M) hn ho
  refine ⟨z,hz,fun g hg => ?_⟩
  obtain ⟨c,hc,e⟩ := h g hg
  exact ⟨c,hc,fun x v => e ⟨x,v⟩⟩
#print axioms Wave3.Formal.manifold
