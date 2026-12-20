import wave3.differential_waring.proof
open Wave3.Global Wave3.Waring
open scoped ContDiff Manifold
variable {n p : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
variable [T2Space M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [SecondCountableTopology M]
local notation "I" => 𝓘(ℝ,Fin n → ℝ)

example [CompactSpace M] (hn : 0 < n) (hp : 2 ≤ p) (ho : Odd p)
    (g : TM I M → ℝ) (hg : Tensor I p g) :
    ∃ f : Fin ((p+2) * ((n+p-1).choose p+n)) → M → ℝ,
      (∀ j, ContMDiff I 𝓘(ℝ) ∞ (f j)) ∧ ∀ x : M, ∀ v : TangentSpace I x,
        (∑ j, (mvfderiv I (f j) x v)^p) = g ⟨x,v⟩ := by
  obtain ⟨f,hf,he⟩ := Wave3.Waring.compact hn hp ho g hg
  exact ⟨f,hf,fun x v => he ⟨x,v⟩⟩

example (hn : 0 < n) (hp : 2 ≤ p) (ho : Odd p)
    (g : TM I M → ℝ) (hg : Tensor I p g) :
    ∃ f : Fin (2*p * ((n+p-1).choose p+n)) → M → ℝ,
      (∀ j, ContMDiff I 𝓘(ℝ) ∞ (f j)) ∧ ∀ x : M, ∀ v : TangentSpace I x,
        (∑ j, (mvfderiv I (f j) x v)^p) = g ⟨x,v⟩ := by
  obtain ⟨f,hf,he⟩ := Wave3.Waring.general hn hp ho g hg
  exact ⟨f,hf,fun x v => he ⟨x,v⟩⟩

#print axioms Wave3.Waring.spanning
#print axioms Wave3.Waring.compact
#print axioms Wave3.Waring.general
