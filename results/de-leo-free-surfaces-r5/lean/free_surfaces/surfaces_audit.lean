import free_surfaces.surfaces
import free_surfaces.immersion

open Wave3.FreeSurfaces
open scoped ContDiff Manifold

-- 1. Concrete base surfaces: S², ℝP², T²
example : CompactSpace S2 ∧ T2Space S2 ∧ ConnectedSpace S2 ∧
    IsManifold 𝓘(ℝ, Plane) ∞ S2 ∧ Projective S2 ∧ Model S2 :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, s2_projective, s2_model⟩

example : ∃ f : S2 → V, FreeEmbedding f := s2_free_embedding

example : CompactSpace RP2 ∧ T2Space RP2 ∧ ConnectedSpace RP2 ∧
    IsManifold 𝓘(ℝ, Plane) ∞ RP2 ∧ Projective RP2 ∧ Model RP2 :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, rp2_projective, rp2_model⟩

example : ∃ f : RP2 → V, FreeEmbedding f := rp2_free_embedding

example : CompactSpace T2 ∧ T2Space T2 ∧ ConnectedSpace T2 ∧
    IsManifold 𝓘(ℝ, Plane) ∞ T2 ∧ Toric T2 ∧ Model T2 :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, t2_toric, t2_model⟩

example : ∃ f : T2 → V, FreeEmbedding f := t2_free_embedding

-- 2. General smooth connected sum ConnSum M N
example (M N : Type) [TopologicalSpace M] [TopologicalSpace N]
    [CompactSpace M] [CompactSpace N] [T2Space M] [T2Space N]
    [Nonempty M] [Nonempty N] [ConnectedSpace M] [ConnectedSpace N]
    [ChartedSpace Plane M] [ChartedSpace Plane N]
    [IsManifold 𝓘(ℝ, Plane) ∞ M] [IsManifold 𝓘(ℝ, Plane) ∞ N]
    [HasFlip M] [HasFlip N] (hM : Model M) (hN : Model N) :
    CompactSpace (ConnSum M N) ∧ T2Space (ConnSum M N) ∧ Nonempty (ConnSum M N) ∧
    ConnectedSpace (ConnSum M N) ∧ IsManifold 𝓘(ℝ, Plane) ∞ (ConnSum M N) ∧
    SumCharts M N (ConnSum M N) ∧ Model (ConnSum M N) ∧
    ∃ f : ConnSum M N → V, FreeEmbedding f :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    connSum_sumCharts M N, connSum_model M N hM hN, connSum_free_embedding M N hM hN⟩

-- 3. Klein bottle (ℝP² # ℝP²)
example : CompactSpace KleinBottle ∧ T2Space KleinBottle ∧ ConnectedSpace KleinBottle ∧
    IsManifold 𝓘(ℝ, Plane) ∞ KleinBottle ∧ Model KleinBottle ∧
    ∃ f : KleinBottle → V, FreeEmbedding f :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    kleinBottle_model, kleinBottle_free_embedding⟩

-- 4. Every closed orientable surface Σ_g (all g : ℕ)
example (g : ℕ) : CompactSpace (OrientableSurface g) ∧ T2Space (OrientableSurface g) ∧
    Nonempty (OrientableSurface g) ∧ ConnectedSpace (OrientableSurface g) ∧
    IsManifold 𝓘(ℝ, Plane) ∞ (OrientableSurface g) ∧ Model (OrientableSurface g) ∧
    ∃ f : OrientableSurface g → (Fin 5 → ℝ),
      ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ, V) ∞ f ∧ Topology.IsEmbedding f ∧
      ∀ x : OrientableSurface g, ∃ c : Chart (OrientableSurface g),
        c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Plane) ∞ (OrientableSurface g) ∧ x ∈ c.source ∧
        Function.Injective (fderiv ℝ (f ∘ c.symm) (c x)) ∧
        (frame (f ∘ c.symm) (c x)).det ≠ 0 := by
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    orientableSurface_model g, ?_⟩
  obtain ⟨f, hf, ht⟩ := orientableSurface_free_embedding g
  refine ⟨f, hf.1, ht, fun x => ?_⟩
  obtain ⟨c, hc, hx, h⟩ := hf.localAt x
  exact ⟨c, hc, hx, derivative_injective h, h.2⟩

-- 5. Every closed non-orientable surface #_{k+1} ℝP² (all k : ℕ)
example (k : ℕ) : CompactSpace (NonOrientableSurface k) ∧ T2Space (NonOrientableSurface k) ∧
    Nonempty (NonOrientableSurface k) ∧ ConnectedSpace (NonOrientableSurface k) ∧
    IsManifold 𝓘(ℝ, Plane) ∞ (NonOrientableSurface k) ∧ Model (NonOrientableSurface k) ∧
    ∃ f : NonOrientableSurface k → (Fin 5 → ℝ),
      ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ, V) ∞ f ∧ Topology.IsEmbedding f ∧
      ∀ x : NonOrientableSurface k, ∃ c : Chart (NonOrientableSurface k),
        c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Plane) ∞ (NonOrientableSurface k) ∧ x ∈ c.source ∧
        Function.Injective (fderiv ℝ (f ∘ c.symm) (c x)) ∧
        (frame (f ∘ c.symm) (c x)).det ≠ 0 := by
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    nonOrientableSurface_model k, ?_⟩
  obtain ⟨f, hf, ht⟩ := nonOrientableSurface_free_embedding k
  refine ⟨f, hf.1, ht, fun x => ?_⟩
  obtain ⟨c, hc, hx, h⟩ := hf.localAt x
  exact ⟨c, hc, hx, derivative_injective h, h.2⟩

-- 6. Arbitrary finite disjoint unions of closed orientable and non-orientable surfaces
example {m : ℕ} (spec : Fin m → ℕ ⊕ ℕ) :
    CompactSpace (SurfaceUnion spec) ∧ T2Space (SurfaceUnion spec) ∧
    IsManifold 𝓘(ℝ, Plane) ∞ (SurfaceUnion spec) ∧ Presented (SurfaceUnion spec) ∧
    ∃ f : SurfaceUnion spec → V, FreeEmbedding f :=
  ⟨inferInstance, inferInstance, inferInstance,
    surfaceUnion_presented spec, surfaceUnion_free_embedding spec⟩

-- Concrete multi-component union: S² ⊔ Σ₂ ⊔ ℝP² ⊔ K²
example : ∃ f : SurfaceUnion ![Sum.inl 0, Sum.inl 2, Sum.inr 0, Sum.inr 1] → V,
    FreeEmbedding f :=
  surfaceUnion_free_embedding ![Sum.inl 0, Sum.inl 2, Sum.inr 0, Sum.inr 1]

-- Empty 2-manifold (m = 0)
example : ∃ f : SurfaceUnion (Fin.elim0 : Fin 0 → ℕ ⊕ ℕ) → V, FreeEmbedding f :=
  surfaceUnion_free_embedding Fin.elim0

-- Axiom audit for every exported theorem
#print axioms Wave3.FreeSurfaces.s2_projective
#print axioms Wave3.FreeSurfaces.s2_model
#print axioms Wave3.FreeSurfaces.s2_free_embedding
#print axioms Wave3.FreeSurfaces.rp2_projective
#print axioms Wave3.FreeSurfaces.rp2_model
#print axioms Wave3.FreeSurfaces.rp2_free_embedding
#print axioms Wave3.FreeSurfaces.t2_toric
#print axioms Wave3.FreeSurfaces.t2_model
#print axioms Wave3.FreeSurfaces.t2_free_embedding
#print axioms Wave3.FreeSurfaces.connSum_sumCharts
#print axioms Wave3.FreeSurfaces.connSum_model
#print axioms Wave3.FreeSurfaces.connSum_free_embedding
#print axioms Wave3.FreeSurfaces.kleinBottle_model
#print axioms Wave3.FreeSurfaces.kleinBottle_free_embedding
#print axioms Wave3.FreeSurfaces.orientableSurface_model
#print axioms Wave3.FreeSurfaces.orientableSurface_free_embedding
#print axioms Wave3.FreeSurfaces.nonOrientableSurface_model
#print axioms Wave3.FreeSurfaces.nonOrientableSurface_free_embedding
#print axioms Wave3.FreeSurfaces.disjointUnion_presented
#print axioms Wave3.FreeSurfaces.disjointUnion_free_embedding
#print axioms Wave3.FreeSurfaces.componentSurface_model
#print axioms Wave3.FreeSurfaces.surfaceUnion_presented
#print axioms Wave3.FreeSurfaces.surfaceUnion_free_embedding
