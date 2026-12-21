import equal_metrics.genus_surfaces
open Gromov Gromov.Targets Gromov.EqualMetrics Wave3.Equal
open scoped ContDiff Manifold

/-- Independent audit: for every genus `g : ℕ`, `Surface g` is a nonempty, compact,
connected smooth 2-manifold (`IsManifold 𝓘(ℝ, R 2) ∞ (Surface g)`) with a global smooth
unit normal field in `ℝ³`, and unconditionally satisfies Gromov 78 equal-metrics
approximation for arbitrary finite `m`-tuples in `ℝ⁷`. -/
example (g : ℕ) :
    Nonempty (Surface g) ∧ CompactSpace (Surface g) ∧ ConnectedSpace (Surface g) ∧
    IsManifold 𝓘(ℝ, R 2) ∞ (Surface g) ∧
    (∃ ν : Surface g → R 3, SmoothMap 2 ν ∧ (∀ p, ν p ⬝ᵥ ν p = 1) ∧
      ∀ (c : Chart 2 (Surface g)) (x : R 2) (_ : x ∈ c.val.target) (v : R 2),
        ν (c.val.symm x) ⬝ᵥ fderiv ℝ (localMap (surfaceEmbed g) c) x v = 0) ∧
    ∀ (m : ℕ) (f : Fin m → Surface g → R 7) (ε : ℝ), (∀ i, Continuous (f i)) → 0 < ε →
      ∃ h : Fin m → Surface g → R 7, (∀ i, Immersion 2 (h i)) ∧
        (∀ i j (c : Chart 2 (Surface g)), ∀ x ∈ c.val.target,
          metric (n := 2) (h i) c x = metric (h j) c x) ∧
        ∀ i x, ‖h i x - f i x‖ < ε := by
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨surfaceUnitNormal g, surfaceUnitNormal_smooth g, surfaceUnitNormal_unit g,
      fun c x hx v => surfaceUnitNormal_ortho g c hx v⟩, ?_⟩
  intro m f ε hf hε
  obtain ⟨h, himm, hmet, hclose⟩ := gromov78_surface_genus g m f ε hf hε
  exact ⟨h, himm, fun i j c _ hx => hmet i j c hx, hclose⟩

#print axioms Wave3.Equal.surfaceEq_regular
#print axioms Wave3.Equal.surfaceSet_isCompact
#print axioms Wave3.Equal.surfaceEmbed_immersion
#print axioms Wave3.Equal.surfaceUnitNormal_unit
#print axioms Wave3.Equal.surfaceUnitNormal_smooth
#print axioms Wave3.Equal.surfaceUnitNormal_ortho
#print axioms Wave3.Equal.surface_equator_circles
#print axioms Wave3.Equal.gromov78_surface_genus
