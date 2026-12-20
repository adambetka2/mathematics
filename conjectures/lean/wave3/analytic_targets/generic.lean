module
public import wave3.analytic_targets.window
public import wave3.analytic_targets.restrict
@[expose] public section
noncomputable section
namespace Wave3.AnalyticTargets
open Gromov Gromov.Targets Gromov.Curved Gromov.Curved.Atlas
open scoped Manifold ContDiff
open Topology Set Filter
variable {n q : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (R n) M] {A : ChartedSpace (R q) N} [B : ChartedSpace (R q) N]
    (hs : A.atlas ⊆ B.atlas) {f : M → N}
    [IsManifold 𝓘(ℝ,R n) ∞ M] [IsManifold 𝓘(ℝ,R q) ∞ N] [T2Space M]

set_option maxHeartbeats 1000000 in
lemma local_window (w : Curved.Window n q f) (hf : Curved.Smooth n q f)
    (x : M) (c : Chart n M) (d : Chart q N) (hc : x ∈ c.val.source) (hd : f x ∈ d.val.source) :
    ∃ (V : Set M) (ε : ℝ), IsOpen V ∧ x ∈ V ∧ 0 < ε ∧ V ⊆ c.val.source ∧
      MapsTo f V d.val.source ∧
      ∀ y ∈ V, ∀ g : M → N, Curved.Smooth n q g → g y ∈ d.val.source →
        ‖atPoint w.order f c d y - atPoint w.order g c d y‖ < ε →
        ∀ i, y ∈ w.K i → g y ∈ (w.dst i).val.source ∧
          ‖atPoint w.order f (w.src i) (w.dst i) y - atPoint w.order g (w.src i) (w.dst i) y‖ <
            w.eps i := by
  let p := (x,(0:Tower n w.order (R q)))
  have ht : ∀ᶠ z in 𝓝 p, ∀ i ∈ {i | x ∈ w.K i}, ∀ g : M → N, Curved.Smooth n q g →
      g z.1 ∈ d.val.source → z.2 = atPoint w.order f c d z.1 - atPoint w.order g c d z.1 →
      g z.1 ∈ (w.dst i).val.source ∧
      ‖atPoint w.order f (w.src i) (w.dst i) z.1 - atPoint w.order g (w.src i) (w.dst i) z.1‖ <
        w.eps i :=
    (w.localFinite.point_finite x).eventually_all.mpr fun i hi =>
      local_test _ hf hc hd (w.source i hi) (w.target i hi) _ (w.pos i)
  obtain ⟨U,hu,T,hT,H⟩ := mem_nhds_prod_iff.mp ht
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hT
  have ha := w.localFinite.eventually_subset (fun i => (w.compact i).isClosed) x
  have hv : ∀ᶠ y in 𝓝 x, y ∈ U ∧ y ∈ c.val.source ∧ f y ∈ d.val.source ∧
      {i | y ∈ w.K i} ⊆ {i | x ∈ w.K i} :=
    (show ∀ᶠ y in 𝓝 x, y ∈ U from hu).and ((c.val.open_source.eventually_mem hc).and
      ((hf.1.continuousAt.eventually (d.val.open_source.eventually_mem hd)).and ha))
  obtain ⟨V,hv',ho,hx⟩ := mem_nhds_iff.mp hv
  refine ⟨V,ε,ho,hx,hε,fun _ hy => (hv' hy).2.1,fun _ hy => (hv' hy).2.2.1,?_⟩
  intro y hy g hg hgd hgj i hi
  let t := atPoint w.order f c d y - atPoint w.order g c d y
  have htm : t ∈ T := he (by simpa [p,Metric.mem_ball,t] using hgj)
  exact H (a := (y,t)) ⟨(hv' hy).1,htm⟩ i ((hv' hy).2.2.2 hi) g hg hgd rfl

variable [Nonempty M] [SecondCountableTopology M]

include hs in
lemma shrink (w : Curved.Window n q f) (hf : Curved.Smooth n q f) :
    ∃ v : @Curved.Window n q M N _ _ _ A f,
      ∀ g, Curved.Smooth n q g → @Curved.Close n q M N _ _ _ A f v g → Curved.Close w g := by
  let c (x : M) := centerChart n x
  let d (x : M) := @centerChart q N _ A (f x)
  choose V ε ho hx hp hc hd ht using fun x => local_window w hf x (c x) (up hs (d x))
    (mem_chart_source (R n) x) (@mem_chart_source (R q) N _ _ A (f x))
  obtain ⟨C,u,hu⟩ := adapted n M V ho hx
  refine ⟨@Curved.Window.mk n q M N _ _ _ A f w.order (c ∘ u) (d ∘ u) C.L C.large C.localFinite
    (fun i => (hu i).trans (hc _)) (fun i => (hd _).mono_left (hu i)) (ε ∘ u) (fun i => hp _),?_⟩
  intro g hg hv i y hy
  obtain ⟨j,hj⟩ := C.covers y
  have hL := interior_subset (C.nested j (interior_subset hj))
  exact ht _ y (hu j hL) g hg (hv j y hL).1 (hv j y hL).2 i hy

include hs in
theorem generic_small {U : Set (M → N)} (hg : Generic n q U) :
    @Generic n q M N _ _ _ A U := by
  refine ⟨fun f hf => (smooth_iff hs).mpr (hg.1 f hf),?_,?_⟩
  · intro f hf
    obtain ⟨w,hw⟩ := hg.2.1 f hf
    obtain ⟨v,hv⟩ := shrink hs w (hg.1 f hf)
    exact ⟨v,fun g h hc => hw g ((smooth_iff hs).mp h) (hv g ((smooth_iff hs).mp h) hc)⟩
  · intro f hf w
    obtain ⟨k,c,d,K,hK,hl,hc,hd,ε,hε⟩ := w
    let v : Curved.Window n q f := ⟨k,c,up hs ∘ d,K,hK,hl,hc,hd,ε,hε⟩
    exact hg.2.2 f ((smooth_iff hs).mp hf) v
end Wave3.AnalyticTargets
