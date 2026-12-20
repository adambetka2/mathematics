module
public import wave3.analytic_targets.statement
@[expose] public section
noncomputable section
namespace Wave3.AnalyticTargets
open Gromov.Targets Gromov.Curved Gromov.Curved.Conormal.Analytic
open scoped Manifold ContDiff
open Topology Set Filter
variable {n q : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (R q) N]
  {h : Tensors q N}
local notation "I" => 𝓘(ℝ,R q)

/-- A maximal analytic atlas contains every transported chart. -/
theorem covered [IsManifold 𝓘(ℝ,R q) ω N]
    (sat : atlas (R q) N = IsManifold.maximalAtlas I ω N) (hc : Cocompact h) :
    Covered h := by
  obtain ⟨K,hK,hs⟩ := hc
  refine ⟨K,hK,fun y => ?_⟩
  obtain ⟨f,hf,hy⟩ := hs y
  refine ⟨f.toHomeomorph,hf,hy,fun d => ?_⟩
  apply sat.ge
  have hd : d.val ∈ IsManifold.maximalAtlas I ω N := IsManifold.subset_maximalAtlas d.property
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · exact (contMDiffOn_of_mem_maximalAtlas hd).comp f.contMDiff.contMDiffOn (fun _ hx => hx)
  · exact f.symm.contMDiff.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hd)

variable {f : N ≃ₜ N} (hf : Preserves h f)
    (ht : ∀ d : Chart q N, f.transOpenPartialHomeomorph d.val ∈ atlas (R q) N)

include hf in
lemma same_metric (d : Chart q N) (x : R q) (hx : x ∈ d.val.target) :
    h ⟨_,ht d⟩ x = h d x := by
  let c : Chart q N := ⟨_,ht d⟩
  have he (z : R q) (hz : z ∈ d.val.target) : f (c.val.symm z) = d.val.symm z :=
    f.apply_symm_apply _
  have hx' : x ∈ domain f c d := ⟨hx,by change f (c.val.symm x) ∈ d.val.source; rw [he x hx];exact d.val.map_target hx⟩
  have hi : inCharts f c d =ᶠ[𝓝 x] id := by
    filter_upwards [d.val.open_target.mem_nhds hx] with z hz
    simp only [inCharts,Function.comp_apply,he _ hz,d.val.right_inv hz,id_eq]
  change h c x = _
  rw [← hf c d x hx']
  funext i j
  simp [induced,hi.fderiv_eq,hi.eq_of_nhds,contract,basisVector,Pi.single_apply,mul_ite]

include hf ht in
lemma pull_patch {p y : N} (P : Patch n h p) (hy : f y ∈ P.W) :
    ∃ Q : Patch n h y, Q.k = P.k := by
  refine ⟨⟨⟨_,ht P.d⟩,P.m,f ⁻¹' P.W,P.k,P.opened.preimage f.continuous,hy,
    fun z hx => P.inside (show f z ∈ P.W from hx),?_,?_⟩,rfl⟩
  · intro z hz
    apply (P.agrees (f z) hz).trans
    filter_upwards [P.d.val.open_target.mem_nhds (P.d.val.map_source (P.inside (show f z ∈ P.W from hz)))] with x hx
    exact (same_metric hf ht P.d x hx).symm
  · intro L hl hc
    have H := P.solve (f '' L) (image_subset_iff.mpr hl) (hc.image f.continuous)
    rw [Set.image_image] at H
    exact H
end Wave3.AnalyticTargets
