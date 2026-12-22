import GlobalEmbedding.Family
import GlobalEmbedding.Extensions
import GlobalEmbedding.Nash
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
#print axioms Wave3.GlobalEmbedding.realizes_scale
#print axioms Wave3.GlobalEmbedding.controls_scale
#print axioms Wave3.GlobalEmbedding.realizable_open_cone
#print axioms Wave3.GlobalEmbedding.realizes_pad
#print axioms Wave3.GlobalEmbedding.open_cone_around_embedded
#print axioms Wave3.GlobalEmbedding.realizes_add_pullback
#print axioms Wave3.GlobalEmbedding.realizes_add_pullback_yangWang
#print axioms Wave3.GlobalEmbedding.scalingRay_family
#print axioms Wave3.GlobalEmbedding.uniform_scaling_ray
#print axioms Wave3.GlobalEmbedding.ratio_of_polynomial_rate

example (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ,R n) ∞ M] (g : Tensors n M) (hg : SmoothTensor g)
    (hpos : ∀ c : Chart n M, ∀ x ∈ c.val.target, ∀ v : R n, v ≠ 0 →
      0 < ∑ i, ∑ j, v i * v j * g c x i j) :
    ∃ (q : ℕ) (X : M → R q),
      ContMDiff 𝓘(ℝ,R n) 𝓘(ℝ,R q) ∞ X ∧
      (∀ p, Function.Injective (mfderiv 𝓘(ℝ,R n) 𝓘(ℝ,R q) X p)) ∧
      Topology.IsEmbedding X ∧
      ∀ c : Chart n M, ∀ x ∈ c.val.target, ∀ i j,
        ∑ r, fderiv ℝ (X ∘ c.val.symm) x (Pi.single i 1) r *
          fderiv ℝ (X ∘ c.val.symm) x (Pi.single j 1) r = g c x i j := by
  obtain ⟨q, X, h1, h2, h3, h4⟩ := nash ⟨hg, hpos⟩
  exact ⟨q, X, h1, h2, h3, fun c x hx i j => congrFun (congrFun (h4 c hx) i) j⟩

#print axioms Wave3.GlobalEmbedding.primitive
#print axioms Wave3.GlobalEmbedding.metric_wave
#print axioms Wave3.GlobalEmbedding.nash
