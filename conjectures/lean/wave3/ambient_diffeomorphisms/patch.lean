module
public import wave3.ambient_diffeomorphisms.inverse
@[expose] public section
noncomputable section
namespace Wave3.Ambient
open Gromov.Targets Set Filter Topology
open scoped ContDiff Manifold NNReal
variable {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]

lemma local_section {f : R n → R q} {s : Set (R n)} (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f s) {a : R n} (ha : a ∈ s)
    (hi : Function.Injective (fderiv ℝ f a)) :
    ∃ r : R q → R n, (∀ᶠ y in 𝓝 (f a), ContDiffAt ℝ ∞ r y ∧ r y ∈ s) ∧
      ∀ᶠ x in 𝓝 a, r (f x) = x := by
  obtain ⟨P,hP⟩ := (fderiv ℝ f a).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let L := P.toContinuousLinearMap
  let g := L ∘ f
  have hg : ContDiffOn ℝ ∞ g s := L.contDiff.comp_contDiffOn hf
  have hga := hg.contDiffAt (hs.mem_nhds ha)
  let e := ContinuousLinearEquiv.refl ℝ (R n)
  have he : HasFDerivAt g (e : R n →L[ℝ] R n) a := by
    have H := L.hasFDerivAt.comp a
      ((hf.contDiffAt (hs.mem_nhds ha)).differentiableAt (by simp)).hasFDerivAt
    have h : L.comp (fderiv ℝ f a) = (e : R n →L[ℝ] R n) := by
      exact ContinuousLinearMap.ext fun x => LinearMap.congr_fun hP x
    rwa [h] at H
  let G := hga.toOpenPartialHomeomorph g he (by simp)
  have h₀ : a ∈ G.source := hga.mem_toOpenPartialHomeomorph_source he (by simp)
  have ht : Tendsto (G.symm ∘ L) (𝓝 (f a)) (𝓝 a) := by
    have H := (G.symm.continuousAt (G.map_source h₀)).tendsto.comp
      (L.continuous.continuousAt (x := f a)).tendsto
    rwa [G.left_inv h₀] at H
  refine ⟨G.symm ∘ L,?_,?_⟩
  · have hc := (hga.fderiv_right (m := 1) (by simp)).continuousAt
    have hi' : Function.Injective (fderiv ℝ g a) := he.fderiv.symm ▸ e.injective
    filter_upwards [ht (hs.mem_nhds ha),
      (hc.tendsto.comp ht) (ContinuousLinearMap.isOpen_injective.mem_nhds hi'),
      L.continuous.continuousAt.tendsto (G.open_target.mem_nhds (G.map_source h₀))] with y hy hi hy'
    have h := hg.contDiffAt (hs.mem_nhds hy)
    obtain ⟨D,hD⟩ := iso (h.differentiableAt (by simp)) hi
    exact ⟨(G.contDiffAt_symm (f₀' := D) hy' hD h).comp y L.contDiff.contDiffAt,hy⟩
  · filter_upwards [G.open_source.mem_nhds h₀] with x hx
    exact G.left_inv hx

structure Patch (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (X : M → R q) where
  c : Chart n M
  r : R q → R n
  V : Set (R q)
  opened : IsOpen V
  bounded : IsCompact (closure V)
  smooth : ∀ y ∈ V, ContDiffAt ℝ ∞ r y
  inside : MapsTo r V c.val.target
  retract : ∀ x, X x ∈ V → c.val.symm (r (X x)) = x

lemma patches {X : M → R q} (hx : Immersion n X) (he : Topology.IsEmbedding X) (x : M) :
    ∃ P : Patch n X, X x ∈ P.V := by
  let c : Chart n M := ⟨chartAt (R n) x,chart_mem_atlas _ _⟩
  have h : x ∈ c.val.source := mem_chart_source _ _
  have ht := c.val.map_source h
  obtain ⟨r,hr,hi⟩ := local_section c.val.open_target (hx.1 c) ht (hx.2 c _ ht)
  rw [show localMap X c (c.val x) = X x by simp [localMap,c.val.left_inv h]] at hr
  have hl : {y | c.val.symm (r (X y)) = y} ∈ 𝓝 x := by
    filter_upwards [(c.val.continuousAt h).tendsto.eventually hi,
      c.val.open_source.mem_nhds h] with y hy hy'
    simpa [localMap,c.val.left_inv hy'] using congrArg c.val.symm hy
  rw [he.isInducing.nhds_eq_comap,mem_comap'] at hl
  obtain ⟨V,hV,ho,hxV⟩ := mem_nhds_iff.mp
    (inter_mem (inter_mem hr hl) (Metric.ball_mem_nhds (X x) zero_lt_one))
  exact ⟨⟨c,r,V,ho,(isCompact_closedBall (X x) 1).of_isClosed_subset isClosed_closure
    (closure_minimal (fun _ hy => Metric.ball_subset_closedBall (hV hy).2) Metric.isClosed_closedBall),
    fun _ hy => (hV hy).1.1.1,fun _ hy => (hV hy).1.1.2,fun _ hy => (hV hy).1.2 rfl⟩,hxV⟩
end Wave3.Ambient
