import wave3.free_surfaces.immersion
open Wave3.FreeSurfaces
open scoped ContDiff Manifold
variable {M N S : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace S]
  [ChartedSpace Plane M] [ChartedSpace Plane N] [ChartedSpace Plane S]
  [Nonempty M] [Nonempty N] [T2Space M] [T2Space N]

example (hs : SumCharts M N S) {f : M → V} {g : N → V} (hf : Free f) (hg : Free g) :
    ∃ h : S → V, Free h :=
  connected_sum hs hf hg

example [CompactSpace S] [T2Space S] [IsManifold 𝓘(ℝ,Plane) ∞ S] (hs : Presented S) :
    ∃ f : S → (Fin 5 → ℝ), ContMDiff 𝓘(ℝ,Plane) 𝓘(ℝ,V) ∞ f ∧ Topology.IsEmbedding f ∧
      ∀ x : S, ∃ c : Chart S, c ∈ IsManifold.maximalAtlas 𝓘(ℝ,Plane) ∞ S ∧ x ∈ c.source ∧
        Function.Injective (fderiv ℝ (f ∘ c.symm) (c x)) ∧
        (frame (f ∘ c.symm) (c x)).det ≠ 0 := by
  obtain ⟨f,hf,ht⟩ := presented_embedding hs
  refine ⟨f,hf.1,ht,fun x => ?_⟩
  obtain ⟨c,hc,hx,h⟩ := hf.localAt x
  exact ⟨c,hc,hx,derivative_injective h,h.2⟩

#print axioms Wave3.FreeSurfaces.collar
#print axioms Wave3.FreeSurfaces.normalize_collar
#print axioms Wave3.FreeSurfaces.connected_sum
#print axioms Wave3.FreeSurfaces.embed
#print axioms Wave3.FreeSurfaces.torus_free
#print axioms Wave3.FreeSurfaces.projective_free
#print axioms Wave3.FreeSurfaces.model_embedding
#print axioms Wave3.FreeSurfaces.presented_embedding
#print axioms Wave3.FreeSurfaces.of_classification
#print axioms Wave3.FreeSurfaces.Free.immersive
