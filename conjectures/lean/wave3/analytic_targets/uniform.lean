module
public import wave3.analytic_targets.metric
@[expose] public section
noncomputable section
namespace Wave3.AnalyticTargets
open Gromov Gromov.Targets Gromov.Curved Gromov.Curved.Conormal.Analytic
open scoped Manifold ContDiff
open Topology Set Filter
variable {n q : ℕ} {N : Type} [TopologicalSpace N] [A : ChartedSpace (R q) N]
    {h : Tensors q N} (hh : SmoothTensor h)
local notation "I" => 𝓘(ℝ,R q)

/-- Uniform chart solvers in the atlas obtained by adding translates. -/
theorem translated_order (hc : SmoothCocompact h) (P : ∀ p : N, Patch n h p)
    (H : @Tensors q N _ (bigger hh))
    (hH : ∀ e : @Chart q N _ (bigger hh), ∀ d, Translation h e.val d →
      ∀ x ∈ e.val.target, H e x = h d x) :
    ∃ k : ℕ, ∀ y : N, ∃ Q : @Patch q N _ (bigger hh) n H y, @Patch.k q N _ (bigger hh) n H y Q ≤ k := by
  obtain ⟨K,hK,hs⟩ := hc
  obtain ⟨s,he⟩ := hK.elim_finite_subcover (fun p => (P p).W)
    (fun p => (P p).opened) (fun p _ => mem_iUnion.mpr ⟨p,(P p).contains⟩)
  refine ⟨s.sup (fun p => (P p).k),fun y => ?_⟩
  obtain ⟨f,hf,hy⟩ := hs y
  obtain ⟨p,hp,hw⟩ := mem_iUnion₂.mp (he hy)
  let d := (P p).d
  let e : @Chart q N _ (bigger hh) :=
    ⟨f.toHomeomorph.transOpenPartialHomeomorph d.val,d,f,hf,rfl⟩
  have he' : Translation h e.val d := ⟨f,hf,rfl⟩
  refine ⟨@Patch.mk q N _ (bigger hh) n H y e (P p).m (f ⁻¹' (P p).W) (P p).k
    ((P p).opened.preimage f.continuous) hw (fun z hz => (P p).inside
      (show f z ∈ (P p).W from hz)) ?_ ?_,Finset.le_sup (f := fun p => (P p).k) hp⟩
  · intro z hz
    refine ((P p).agrees (f z) hz).trans ?_
    have ht : e.val (z) ∈ e.val.target := e.val.map_source
      ((P p).inside (show f z ∈ (P p).W from hz))
    filter_upwards [e.val.open_target.mem_nhds ht] with x hx
    exact (hH e d he' x hx).symm
  · intro L hl hl'
    have hL := (P p).solve (f '' L) (image_subset_iff.mpr hl) (hl'.image f.continuous)
    rw [Set.image_image] at hL
    exact hL
end Wave3.AnalyticTargets
