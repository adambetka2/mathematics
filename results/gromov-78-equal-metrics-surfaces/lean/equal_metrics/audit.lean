import equal_metrics.proof
import equal_metrics.genus_surfaces
open Gromov Gromov.Targets Gromov.EqualMetrics Wave3.Equal
example (M : Type) [TopologicalSpace M] [ChartedSpace (R 2) M] [CompactSpace M]
    (e : M → R 3) (hi : Function.Injective e) (he : Immersion 2 e)
    (m : ℕ) (f : Fin m → M → R 7) (ε : ℝ) (hf : ∀ i, Continuous (f i)) (hε : 0 < ε) :
    ∃ g : Fin m → M → R 7, (∀ i, Immersion 2 (g i)) ∧
      (∀ i j (c : Chart 2 M), ∀ x ∈ c.val.target, metric (n := 2) (g i) c x = metric (g j) c x) ∧
      ∀ i x, ‖g i x - f i x‖ < ε := by
  obtain ⟨g,hi,hm,hc⟩ := gromov78_embedded_surfaces M ⟨e,hi,he⟩ m f ε hf hε
  exact ⟨g,hi,fun i j c _ hx => hm i j c hx,hc⟩
#print axioms Wave3.Equal.embedded
#print axioms Wave3.Equal.gromov78_embedded_surfaces
#print axioms Wave3.Equal.gromov78_surface_genus
