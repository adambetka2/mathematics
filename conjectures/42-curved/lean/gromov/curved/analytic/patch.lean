module

public import gromov.curved.analytic.order

@[expose] public section

/-! For each point choose one chart in the given atlas in which the
metric is real analytic at that point. No condition is imposed on the
other coordinate representations. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Conormal.Analytic
open Gromov.Jets Gromov.Jets.RealChart Gromov.Curved.FreeMap

variable {n q k : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (R q) N]
    {h : Tensors q N}

def LocallyAnalytic (h : Tensors q N) :=
  ∀ y : N, ∃ d : Chart q N, y ∈ d.val.source ∧ AnalyticAt ℝ (h d) (d.val y)

/-- Data on an actual open neighborhood in the target. -/
structure Patch (n : ℕ) (h : Tensors q N) (p : N) where
  d : Chart q N
  m : R q → Mat q
  W : Set N
  k : ℕ
  opened : IsOpen W
  contains : p ∈ W
  inside : W ⊆ d.val.source
  agrees : ∀ y ∈ W, m =ᶠ[𝓝 (d.val y)] h d
  solve : ∀ L ⊆ W, IsCompact L → Nonempty (Atlas.ChartSolver n k m (d.val '' L))

theorem extend_chart (hh : PseudoMetric h) (d : Chart q N) {p : N} (hp : p ∈ d.val.source) :
    ∃ (m : R q → Mat q) (W : Set N), Metric m ∧ IsOpen W ∧ p ∈ W ∧
      ∀ y ∈ W, m =ᶠ[𝓝 (d.val y)] h d := by
  obtain ⟨F,hF,hU,hE⟩ := Atlas.compress d.val.open_target (d.val.map_source hp)
  obtain ⟨S,hs,ho,hy⟩ := _root_.mem_nhds_iff.mp hE
  refine ⟨h d ∘ F,_,⟨?_,fun w => hh.1.2.1 d _ (hU w),fun w => hh.2 d _ (hU w)⟩,
    d.val.isOpen_inter_preimage ho,⟨hp,hy⟩,?_⟩
  · exact contDiff_iff_contDiffAt.mpr fun w =>
      ((hh.1.1 d).contDiffAt (d.val.open_target.mem_nhds (hU w))).comp (f := F) w hF.contDiffAt
  · intro y h
    filter_upwards [ho.eventually_mem h.2] with z hz
    exact congrArg _ (show F z = z from hs hz)

theorem patch_at (hn : 0 < n) (hq : slots n < q) (hh : PseudoMetric h)
    (ha : LocallyAnalytic h) (p : N) : Nonempty (Patch n h p) := by
  obtain ⟨d,hp,hA⟩ := ha p
  obtain ⟨m,W,hm,ho,hP,he⟩ := extend_chart hh d hp
  have ha' := hA.congr (he p hP).symm
  obtain ⟨V,k,hv,hp',hs⟩ := chart hn hq hm ha'
  refine ⟨⟨d,m,W ∩ (d.val.source ∩ d.val ⁻¹' V),k,
    ho.inter (d.val.isOpen_inter_preimage hv),⟨hP,hp,hp'⟩,fun _ hy => hy.2.1,
    fun _ hy => he _ hy.1,?_⟩⟩
  intro L hl hc
  refine hs _ ?_ (hc.image_of_continuousOn (d.val.continuousOn.mono
    (fun _ hy => (hl hy).2.1))).isClosed
  rintro _ ⟨y,hy,rfl⟩
  exact (hl hy).2.2

end Gromov.Curved.Conormal.Analytic
