import wave3.ambient_diffeomorphisms.proof
open Wave3.Ambient Gromov.Targets
open scoped ContDiff Manifold
variable {n q : ℕ} {M : Type} [Nonempty M] [TopologicalSpace M] [CompactSpace M]
  [ChartedSpace (R n) M] [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ,R n) ∞ M]

example (hn : 0 < n) (hq : n*(n+1)/2 < q) :
    ∃ U : Set (M → R q), GoodSet n U ∧
      ∀ X ∈ U, Topology.IsEmbedding X →
      ∃ w : Window n M, ∀ h : Tensors n M, SmoothTensor h → Close w (metric X) h →
      ∃ F : R q ≃ₜ R q, ContDiff ℝ ∞ (F : R q → R q) ∧ ContDiff ℝ ∞ (F.symm : R q → R q) ∧
        HasCompactSupport (fun y => F y - y) ∧
        ∀ c : Chart n M, ∀ x ∈ c.val.target, metric (F ∘ X) c x = h c x := by
  obtain ⟨U,hu,h⟩ := gromov33 (M := M) hn hq
  refine ⟨U,hu,fun X hx he => ?_⟩
  obtain ⟨w,hw⟩ := h X hx he
  refine ⟨w,fun g hg hc => ?_⟩
  obtain ⟨F,hF,hi,hk,hm⟩ := hw g hg hc
  exact ⟨F,hF,hi,hk,fun c _ hx => hm c hx⟩
#print axioms Wave3.Ambient.ambient_extension
#print axioms Wave3.Ambient.gromov33
