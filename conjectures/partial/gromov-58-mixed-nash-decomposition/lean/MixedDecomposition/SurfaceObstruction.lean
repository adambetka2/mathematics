module

public import MixedDecomposition.DiskLift

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology Wave3.Elliptic
open scoped ContDiff Manifold

namespace Wave3.Mixed.Surface

local notation "J" => 𝓘(ℝ, Plane)
local notation "R" => 𝓘(ℝ, ℝ)


theorem sign_constraint : SignConstraint := by
  intro S _ _ _ g hG w h f u hg
  obtain ⟨π,_,hs,hπ,hi⟩ := hG
  constructor
  · intro p hp
    obtain ⟨x,rfl⟩ := hs p
    have hh := at_potential (local_frame hπ hi hg x) (scalar_max hπ x x hp)
    simpa using hh
  · intro p hp
    obtain ⟨x,rfl⟩ := hs p
    have hh := at_first (local_frame hπ hi hg x).self_of_nhds (scalar_max hπ x x hp)
    simpa using hh

variable {S : Type} [TopologicalSpace S] [ChartedSpace Plane S]
    [IsManifold J ∞ S] [CompactSpace S] [Nonempty S] {g : Metric2 S} {w h f u : S → ℝ}

theorem opposite_signs (hG : Hyperbolic g) (hg : MixedMetric g w h f u) :
    (∃ p, w p < 0) ∧ (∃ p, 0 < w p) := by
  obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hg.potential.continuous.continuousOn
  obtain ⟨t,_,ht⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hg.first.continuous.continuousOn
  have ⟨ha,hb⟩ := sign_constraint S g hG w h f u hg
  exact ⟨⟨p,ha p (hp.isLocalMax univ_mem)⟩,⟨t,hb t (ht.isLocalMax univ_mem)⟩⟩

theorem no_nonnegative (hG : Hyperbolic g) (hw : ∀ p, 0 ≤ w p) (hg : MixedMetric g w h f u) :
    False := by
  obtain ⟨x,hx⟩ := (opposite_signs hG hg).1
  exact (hw x).not_gt hx

theorem hyperbolic_surface : Hyperbolic surfaceMetric :=
  ⟨cover,cover_covering,cover_surjective,cover_smooth,metric_cover⟩

theorem one_weight : OneWeight := by
  refine ⟨Closed,inferInstance,inferInstance,inferInstance,
    ChartedSpace.secondCountable_of_sigmaCompact Plane Closed,inferInstance,inferInstance,
    inferInstance,surfaceMetric,surface_riemannian,hyperbolic_surface,?_,?_,?_⟩
  · rintro ⟨w,h,f,u,hw,hg⟩
    exact no_nonnegative hyperbolic_surface hw hg
  · rintro ⟨ψ,h,f,u,_,hg⟩
    exact no_nonnegative hyperbolic_surface (fun _ => sq_nonneg _) hg
  · exact fun _ _ _ _ => opposite_signs hyperbolic_surface

end Wave3.Mixed.Surface
end
