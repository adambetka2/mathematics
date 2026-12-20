import wave3.global_embedding.family
open Gromov Gromov.Targets Wave3.GlobalEmbedding
open scoped ContDiff Manifold

example : YangWang ↔
    ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ,R n) ∞ M],
      ∀ g : Tensors n M, Riemannian g → ∃ X : M → R (n * (n+1) / 2 + 28),
        ContMDiff 𝓘(ℝ,R n) 𝓘(ℝ,R (n*(n+1)/2+28)) ∞ X ∧
        (∀ p, Function.Injective (mfderiv 𝓘(ℝ,R n) 𝓘(ℝ,R (n*(n+1)/2+28)) X p)) ∧
        Topology.IsEmbedding X ∧
        ∀ c : Chart n M, ∀ x ∈ c.val.target, metric X c x = g c x :=
  Iff.rfl

#print axioms Wave3.GlobalEmbedding.margin
#print axioms Wave3.GlobalEmbedding.budgets
#print axioms Wave3.GlobalEmbedding.corrected
#print axioms Wave3.GlobalEmbedding.two_steps
#print axioms Wave3.GlobalEmbedding.seed
#print axioms Wave3.GlobalEmbedding.trivial_source
#print axioms Wave3.GlobalEmbedding.neighborhood
#print axioms Wave3.GlobalEmbedding.ratio
#print axioms Wave3.GlobalEmbedding.uniform
