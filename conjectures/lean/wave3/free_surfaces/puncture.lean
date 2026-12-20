module
public import wave3.free_surfaces.surface
@[expose] public section
noncomputable section
namespace Wave3.FreeSurfaces
open scoped ContDiff Manifold
open Filter Topology Set Module
variable {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
local notation "I" => 𝓘(ℝ,Plane)

open Metric Real
variable [T2Space M] {f : M → V}
set_option maxHeartbeats 600000

structure Ready (p : Spot M) (δ : ℝ) (g : M → V) (J : CirclePoint → V) : Prop where
  free : Free g
  annulus : ∀ z : Plane, z.1 ∈ Icc (0:ℝ) 1 → Regular (J ∘ circ) z
  outer : ∀ᶠ u in 𝓝 (1:ℝ), ∀ θ, J (circ (u,θ)) = g (p.map (point δ u θ))
  inner : ∀ᶠ u in 𝓝 (0:ℝ), ∀ θ, J (circ (u,θ)) = cylinder δ (u,θ)

theorem puncture (hf : Free f) (p : Spot M) (h : Regular (f ∘ p.map) 0) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ g J, Ready p δ g J := by
  classical
  obtain ⟨A,v,ha,hδ⟩ := normalize_collar h (p.local_smooth hf)
  filter_upwards [hδ,p.small,self_mem_nhdsWithin] with δ hd hs hpos
  change 0 < δ at hpos
  obtain ⟨G,J,hg,he,hj,ho,hi⟩ := hd
  let g (x : M) := if x ∈ p.chart.source then G (p.coords x) else affine A v (f x)
  let K := closedBall (0:Plane) (4*δ)
  have hk : IsCompact (p.map '' K) := by
    refine (isCompact_closedBall _ _).image_of_continuousOn ?_
    exact p.chart.symm.continuousOn.comp (f := fun z => p.center + z)
      (by fun_prop) hs
  have heq (z : Plane) (hz : z ∈ K) : g (p.map z) = G z := by
    have hu := hs _ hz
    simp [g,Spot.map,Spot.coords,p.chart.map_target hu,p.chart.right_inv hu]
  refine ⟨g,J,?_,hj,?_,hi⟩
  · apply free_of_charts
    intro x
    by_cases hx : x ∈ p.map '' K
    · obtain ⟨z,hz,rfl⟩ := hx
      have hu := hs _ hz
      have hw : p.map z ∈ p.chart.source := p.chart.map_target hu
      refine ⟨p.chart,p.smooth,hw,?_⟩
      have hd' : Regular (fun t => G (-p.center+t)) (p.chart (p.map z)) := by
        apply translate
        rw [Spot.map,p.chart.right_inv hu,neg_add_cancel_left]
        exact hg z (by simpa [K,mem_closedBall] using hz)
      apply hd'.congr
      filter_upwards [p.chart.open_target.eventually_mem (p.chart.map_source hw)] with t ht
      simp [g,Spot.coords,p.chart.map_target ht,p.chart.right_inv ht,sub_eq_neg_add]
    · obtain ⟨d,hc,hy,hr⟩ := hf.localAt x
      refine ⟨d,hc,hy,(hr.aff ha v).congr ?_⟩
      have ht : Tendsto d.symm (𝓝 (d x)) (𝓝 x) := by
        simpa [d.left_inv hy] using (d.symm.continuousAt (d.map_source hy)).tendsto
      filter_upwards [ht.eventually (hk.isClosed.isOpen_compl.eventually_mem hx)] with t htx
      let y := d.symm t
      change g y = affine A v (f y)
      by_cases hw : y ∈ p.chart.source
      · have hb : 4*δ < ‖p.coords y‖ := by
          by_contra! hn
          apply htx
          refine ⟨p.coords y,by simpa [K,mem_closedBall] using hn,?_⟩
          simp [Spot.coords,Spot.map,p.chart.left_inv hw,y]
        simp only [g,ite_eq_left hw,he _ hb,Function.comp_apply]
        simp [Spot.coords,Spot.map,p.chart.left_inv hw]
      · simp [g,hw]
  · filter_upwards [ho,point_small hpos] with u hu hw θ
    exact (hu θ).trans (heq _ (hw θ)).symm
end Wave3.FreeSurfaces
