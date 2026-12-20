module
public import wave3.analytic_targets.proof

@[expose] public section
noncomputable section
namespace Wave3.AnalyticTargets
open Gromov Gromov.Targets Gromov.Curved Gromov.Curved.Conormal.Analytic
open scoped Manifold ContDiff
open Topology Set Filter
variable {q : ℕ} {N : Type} [TopologicalSpace N] [A : ChartedSpace (R q) N]
  {h : Tensors q N}
local notation "I" => 𝓘(ℝ,R q)

/-- Smooth isometries suffice once the local analytic charts are given. -/
def SmoothCocompact (h : Tensors q N) : Prop :=
  ∃ K : Set N, IsCompact K ∧ ∀ y : N,
    ∃ f : N ≃ₘ⟮I,I⟯ N, Preserves h f ∧ f y ∈ K

lemma weaken (hc : Cocompact h) : SmoothCocompact h := by
  obtain ⟨K,hK,hs⟩ := hc
  refine ⟨K,hK,fun y => ?_⟩
  obtain ⟨f,hf,hy⟩ := hs y
  exact ⟨⟨f.toEquiv,f.contMDiff.of_le le_top,f.symm.contMDiff.of_le le_top⟩,hf,hy⟩

/-- A translated chart, together with the original metric matrix that
is to be used in it. -/
def Translation (h : Tensors q N) (e : OpenPartialHomeomorph N (R q)) (d : Chart q N) :=
  ∃ f : N ≃ₘ^∞⟮I,I⟯ N, Preserves h f ∧ e = f.toHomeomorph.transOpenPartialHomeomorph d.val

lemma refl_preserves (hh : SmoothTensor h) : Preserves h id := by
  intro c d x hx
  funext i j
  rw [hh.2.2 c d x hx.1 hx.2]
  simp only [induced,contract,inCharts,J,Function.id_comp,Function.comp_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma original (hh : SmoothTensor h) (d : Chart q N) : Translation h d.val d :=
  ⟨Diffeomorph.refl I N ∞,refl_preserves hh,by
    apply OpenPartialHomeomorph.toPartialEquiv_injective
    rfl⟩

@[instance_reducible] def bigger (hh : SmoothTensor h) : ChartedSpace (R q) N where
  atlas := {e | ∃ d, Translation h e d}
  chartAt := chartAt (R q)
  mem_chart_source := mem_chart_source (R q)
  chart_mem_atlas := fun x => ⟨_,original hh (Atlas.centerChart q x)⟩

lemma subset (hh : SmoothTensor h) : A.atlas ⊆ (bigger hh).atlas :=
  fun e he => ⟨_,original hh ⟨e,he⟩⟩

lemma compatible [IsManifold 𝓘(ℝ,R q) ∞ N] (hh : SmoothTensor h)
    {e : OpenPartialHomeomorph N (R q)} (he : e ∈ (bigger hh).atlas) :
    e ∈ IsManifold.maximalAtlas I ∞ N := by
  obtain ⟨d,f,_,rfl⟩ := he
  have hd : d.val ∈ IsManifold.maximalAtlas I ∞ N := IsManifold.subset_maximalAtlas d.property
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · exact (contMDiffOn_of_mem_maximalAtlas hd).comp f.contMDiff.contMDiffOn (fun _ hx => hx)
  · exact f.symm.contMDiff.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hd)

theorem bigger_manifold [IsManifold 𝓘(ℝ,R q) ∞ N] (hh : SmoothTensor h) :
    @IsManifold _ _ _ _ _ _ _ I ∞ N _ (bigger hh) := by
  have hc : ∀ {e e'}, e ∈ (bigger hh).atlas → e' ∈ (bigger hh).atlas →
      e.symm.trans e' ∈ contDiffGroupoid ∞ I :=
    fun he hd => IsManifold.compatible_of_mem_maximalAtlas (compatible hh he) (compatible hh hd)
  let : ChartedSpace (R q) N := bigger hh
  exact { compatible := hc }

end Wave3.AnalyticTargets
