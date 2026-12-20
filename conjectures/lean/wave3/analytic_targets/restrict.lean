module
public import wave3.analytic_targets.align
@[expose] public section
noncomputable section
namespace Wave3.AnalyticTargets
open Gromov Gromov.Targets Gromov.Curved Gromov.Curved.Atlas
open scoped Manifold ContDiff
open Topology Set Filter
variable {n q : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (R n) M] {A : ChartedSpace (R q) N} [B : ChartedSpace (R q) N]
    (hs : A.atlas ⊆ B.atlas) {f : M → N}

include hs in
lemma smooth_iff [IsManifold 𝓘(ℝ,R q) ∞ N] :
    @Curved.Smooth n q M N _ _ _ A f ↔ Curved.Smooth n q f := by
  constructor
  · intro hf
    refine ⟨hf.1,fun c d x hx => ContDiffAt.contDiffWithinAt ?_⟩
    let a := @centerChart q N _ A (f (c.val.symm x))
    let e := up hs a
    have he : f (c.val.symm x) ∈ e.val.source := @mem_chart_source (R q) N _ _ A _
    have ho : IsOpen (Curved.domain f c e) :=
      c.val.symm.isOpen_inter_preimage (hf.1.isOpen_preimage _ e.val.open_source)
    have hx' : x ∈ Curved.domain f c e := ⟨hx.1,he⟩
    have hg : ContDiffAt ℝ ∞ (inCharts f c e) x := (hf.2 c a).contDiffAt (ho.mem_nhds hx')
    have ht := change_smooth (to_target (e := d) hx' hx.2)
    apply (ht.comp x hg).congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hx'] with u hu
    exact congrArg d.val (e.val.left_inv hu.2).symm
  · intro hf
    exact ⟨hf.1,fun c d => hf.2 c (up hs d)⟩

lemma restrict_inverse {U : Set (M → N)} {h : @Tensors q N _ A} {H : Tensors q N}
    (hh : ∀ d : @Chart q N _ A, ∀ x ∈ d.val.target, H (up hs d) x = h d x)
    (hi : Inverts n H U) : @Inverts q N _ A n M _ _ h U := by
  obtain ⟨a,b,Ω,r,ho,ht,hf⟩ := hi
  refine ⟨a,b,fun c d => Ω c (up hs d),fun c d => r c (up hs d),
    fun c d => ho c (up hs d),fun f h c d => ht f h c (up hs d),?_⟩
  intro f hu g hg
  obtain ⟨V,hV,he⟩ := hf f hu g hg
  refine ⟨fun d => V (up hs d),⟨fun c d => hV.1 c (up hs d),
    fun d e => hV.2 (up hs d) (up hs e)⟩,?_⟩
  intro c d x hx
  obtain ⟨hz,hr⟩ := he c (up hs d) x hx
  have hw : H (up hs d) =ᶠ[𝓝 (inCharts f c (up hs d) x)] h d :=
    (d.val.open_target.eventually_mem (d.val.map_source hx.2)).mono (hh d)
  unfold change at hz
  rw [hw.fderiv_eq,hw.eq_of_nhds] at hz
  exact ⟨hz,hr⟩

end Wave3.AnalyticTargets
