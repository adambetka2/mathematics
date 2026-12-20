module

public import gromov.atlas

@[expose] public section

/-! Compactly supported perturbations on a manifold. A parameter
changes the map on a single enlarged compact set and can enforce
avoidance on its inner compact set. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Universal Gromov.Jets.RealChart

namespace Gromov.Targets

variable {n q k : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    {ι : Type} [Fintype ι]

def adjust (X : M → R q) (Y : ι → M → R q) (u : Params ι) (x : M) : R q :=
  X x + ∑ i, u i • Y i x

omit [TopologicalSpace M] in
@[simp] lemma adjust_zero (X : M → R q) (Y : ι → M → R q) : adjust X Y 0 = X := by
  ext p
  simp [adjust]

lemma adjust_smooth {X : M → R q} {Y : ι → M → R q}
    (hX : SmoothMap n X) (hY : ∀ i, SmoothMap n (Y i)) (u : Params ι) :
    SmoothMap n (adjust X Y u) := fun c =>
  (onPatch_iff c.val.open_target _).mp
    (addFamily_onPatch (patch_of_map hX c) (fun i => patch_of_map (hY i) c) u)

omit [TopologicalSpace M] in
lemma adjust_out {X : M → R q} {Y : ι → M → R q} {K : Set M}
    (hY : ∀ i, ∀ x ∉ K, Y i x = 0) (u : Params ι) : EqOn (adjust X Y u) X Kᶜ := by
  intro x hx
  simp [adjust,fun i => hY i x hx]

def SmoothScalar (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M] (f : M → ℝ) :=
  ∀ c : Chart n M, OnPatch c.val.target (f ∘ c.val.symm)

variable [IsManifold 𝓘(ℝ, R n) ∞ M]

lemma scalar_of_smooth {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ,R n) 𝓘(ℝ,ℝ) ∞ f) :
    SmoothScalar n f := fun c x =>
  contMDiffAt_iff_contDiffAt.mp ((hf _).comp x.val (inv_chart (c := c) x.property))

lemma extend_local (c : Chart n M) {K : Set M} (hK : IsClosed K) (hi : K ⊆ c.val.source)
    {Y : M → R q} (hz : ∀ x ∉ K, Y x = 0)
    (hy : OnPatch c.val.target (localMap Y c)) : SmoothMap n Y := by
  intro d
  apply (onPatch_iff d.val.open_target _).mp
  intro x
  by_cases hx : d.val.symm x.val ∈ K
  · have ho : x.val ∈ overlap d c := ⟨x.property,hi hx⟩
    exact ((hy ⟨_,(switched ho).1⟩).comp (f := changeCoord d c) x.val
      (change_smooth ho)).congr_of_eventuallyEq (map_change ho Y)
  · apply (contDiffAt_const (c := (0 : R q))).congr_of_eventuallyEq
    filter_upwards [(d.val.symm.continuousAt x.property).preimage_mem_nhds
      (hK.isOpen_compl.mem_nhds hx)] with y h
    exact hz _ h

variable [T2Space M] [SecondCountableTopology M]

lemma Cover.cutoff (C : Cover n M) (i : ℕ) :
    ∃ f : M → ℝ, SmoothScalar n f ∧ (∀ x ∈ C.K i, ∀ᶠ y in 𝓝 x, f y = 1) ∧
      ∀ x ∉ C.L i, f x = 0 := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (R n) M
  obtain ⟨f,he,hz,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (n := ⊤) 𝓘(ℝ,R n) (C.compact i).isClosed (C.nested i)
  exact ⟨f,scalar_of_smooth f.contMDiff,fun _ hx => he.filter_mono (nhds_le_nhdsSet hx),hz⟩

theorem Cover.perturb (C : Cover n M) (i : ℕ) (hn : 0 < n) (hq : slots n < q)
    {b : RingX n q} (hb : Covered (limit n) b) (hk : Expr.weight b ≤ k) :
    ∃ Y : Parameters n q → M → R q, (∀ a, SmoothMap n (Y a)) ∧
      (∀ a, ∀ x ∉ C.L i, Y a x = 0) ∧ ∀ X, SmoothMap n X →
      Dense {u : Params (Parameters n q) | C.goodAt b k (adjust X Y u) i} := by
  let c := C.chart i
  obtain ⟨f,hs,he,hz⟩ := C.cutoff i
  by_cases h : (C.K i).Nonempty
  · obtain ⟨p,hp⟩ := h
    obtain ⟨Z,hZ,hd⟩ := chart_dense hn hq hb hk c.val.open_target
      ⟨c.val p,c.val.map_source (C.small_inside i hp)⟩
    let Y : Parameters n q → M → R q := fun a x => f x • Z a (c.val x)
    have hzero (a : Parameters n q) (x : M) (hx : x ∉ C.L i) : Y a x = 0 := by
      simp [Y,hz x hx]
    refine ⟨Y,fun a => extend_local c (C.large i).isClosed (C.inside i) (hzero a) ?_,
      hzero,fun X hX => (hd _ (patch_of_map hX c)).mono ?_⟩
    · intro x
      apply ((hs c x).fun_smul (hZ a x)).congr_of_eventuallyEq
      filter_upwards [c.val.eventually_right_inverse x.property] with y hy
      simp [localMap,Y,hy]
    · intro u hu
      refine fits_congr (X := addFamily (localMap X c) Z u) ?_ ?_
      · rintro _ ⟨x,hx,rfl⟩
        have hxs := C.small_inside i hx
        filter_upwards [c.val.eventually_right_inverse (c.val.map_source hxs),
          (he x hx).filter_mono (c.val.tendsto_symm hxs)] with y hy hy'
        change f (c.val.symm y) = 1 at hy'
        simp [localMap,addFamily,adjust,Y,c,hy,hy']
      · rintro _ ⟨x,hx,rfl⟩
        exact hu _ (c.val.map_source (C.small_inside i hx))
  · refine ⟨fun _ _ => 0,fun _ _ => contDiffOn_const,fun _ _ _ => rfl,fun _ _ => ?_⟩
    apply dense_univ.mono
    rintro u _ y ⟨p,hp,_⟩
    exact (h ⟨p,hp⟩).elim

end Gromov.Targets
end
