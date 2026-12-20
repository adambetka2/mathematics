module

public import gromov.curved.atlas_shift

@[expose] public section

/-! Meet an open jet relation on one compact set while preserving all previous tests. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Atlas

variable {n q : ℕ}

variable {k b : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    {C : Cover n M} {D : Cover q N} {f g : M → N}
    {c : Chart n M} {d : Chart q N} {x : M}
    {O : ℕ → Set (Tower n k (R q))}

open Gromov.Jets.RealChart
variable {ι : Type} [Fintype ι] {Y : ι → M → R q} {L : Set M} {u : Params ι}

def DenseOnPatches (A : Set (Tower n k (R q))) : Prop :=
  ∀ (U : Set (R n)), IsOpen U → ∀ _ : U, ∀ X : R n → R q, OnPatch U X →
    ∃ (ι : Type) (_ : Fintype ι) (Z : ι → R n → R q), (∀ i, OnPatch U (Z i)) ∧
      Dense {u : Params ι | Whitney.Meets A (addFamily X Z u) U}

variable [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ,R n) ∞ M]

theorem localize {K : Set M} (hK : IsCompact K) (hL : IsCompact L) (hi : K ⊆ interior L)
    (hc : L ⊆ c.val.source) (hd : MapsTo g L d.val.source) (hg : Smooth n q g)
    {Z : ι → R n → R q} (hz : ∀ i, OnPatch (domain g c d) (Z i)) :
    ∃ Y : ι → M → R q, ShiftData n d g Y L ∧ ∀ x ∈ K, ∀ u, Valid d g Y u L →
      inCharts (shift d g Y u) c d =ᶠ[𝓝 (c.val x)] addFamily (inCharts g c d) Z u := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (R n) M
  obtain ⟨a,ha,ha',_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (n := ⊤) 𝓘(ℝ,R n) hK.isClosed hi
  let Y : ι → M → R q := fun i y => a y • Z i (c.val y)
  have out (i : ι) (y : M) (hy : y ∉ L) : Y i y = 0 := by simp [Y,ha' y hy]
  have hs : ∀ i, SmoothMap n (Y i) := by
    intro i
    apply extend_local c hL.isClosed hc (out i)
    intro x
    by_cases h : c.val.symm x.val ∈ L
    · have h₀ : x.val ∈ domain g c d := ⟨x.property,hd h⟩
      apply ((scalar_of_smooth a.contMDiff c x).fun_smul
        (hz i ⟨x.val,h₀⟩)).congr_of_eventuallyEq
      filter_upwards [c.val.eventually_right_inverse x.property] with y hy
      simp [localMap,Y,hy]
    · apply (contDiffAt_const (c := (0 : R q))).congr_of_eventuallyEq
      filter_upwards [(c.val.symm.continuousAt x.property).preimage_mem_nhds
        (hL.isClosed.isOpen_compl.mem_nhds h)] with y hy
      exact out i _ hy
  have H : ShiftData n d g Y L := ⟨hg,hs,hL,hd,out⟩
  refine ⟨Y,H,fun x hx u hu => ?_⟩
  have hLx := interior_subset (hi hx)
  have ha₀ : ∀ᶠ y in 𝓝 x, a y = 1 := ha.filter_mono (nhds_le_nhdsSet hx)
  have hh : ∀ᶠ y in 𝓝 x, g y ∈ d.val.source :=
    hg.1.continuousAt.eventually (d.val.open_source.eventually_mem (hd hLx))
  filter_upwards [c.val.eventually_right_inverse (c.val.map_source (hc hLx)),
    (ha₀.and hh).filter_mono (c.val.tendsto_symm (hc hLx))] with y he h
  have h₁ : a (c.val.symm y) = 1 := h.1
  have h₂ : g (c.val.symm y) ∈ d.val.source := h.2
  simp only [inCharts,Function.comp_apply,shift,ite_eq_left h₂,
    d.val.right_inv (H.valid_at hu h₂)]
  simp [adjust,addFamily,Y,h₁,he]

def Stage (A : Plan C D f) (O : ℕ → Set (Tower n k (R q))) (w : Curved.Window n q f)
    (r : ℕ) (g : M → N) :=
  Smooth n q g ∧ A.safe g ∧ Curved.Close w g ∧ ∀ i < r, A.ready O g i

variable [IsManifold 𝓘(ℝ,R q) ∞ N] {w : Curved.Window n q f} {A : Plan C D f}

theorem improve (hf : Smooth n q f) (ho : ∀ j, IsOpen (O j))
    (hr : ∀ j, DenseOnPatches (O j)) (r : ℕ) (h : Stage A O w r g) :
    ∃ z, Stage A O w (r+1) z ∧ EqOn z g (A.L r)ᶜ := by
  obtain ⟨hg,hv,hw,old⟩ := h
  by_cases h : (A.K r).Nonempty
  · obtain ⟨y,hy⟩ := h
    let c := A.left r
    let d := A.right r
    have hc : A.L r ⊆ c.val.source := A.source r
    have hd := A.maps hv r
    have hi (x) (hx : x ∈ A.K r) : c.val x ∈ domain g c d :=
      at_dom (hc (A.small r hx)) (hd (A.small r hx))
    obtain ⟨α,_,Z,hZ,hz⟩ := hr (A.dst r) _ (dom_open hg c d) ⟨_,hi y hy⟩ (inCharts g c d)
      ((onPatch_iff (dom_open hg c d) _).mpr (hg.2 c d))
    obtain ⟨Y,H,he⟩ := localize (A.compact r) (A.large r) (A.nested r) hc hd hg hZ
    let F := shift d g Y
    have prev : ∀ᶠ u in 𝓝 (0 : Params α), ∀ j ∈ Finset.range r, A.ready O (F u) j :=
      (Finset.eventually_all _).mpr fun j hj =>
        H.motion.ready A ho hv (old j (Finset.mem_range.mp hj))
    have win := H.motion.close (A.large r) hf w hw
    have safe := H.motion.safe A (A.large r) hv
    obtain ⟨u,hu,hu',hv',hw',hprev⟩ := hz.inter_nhds_nonempty
      (H.small.and (safe.and (win.and prev)))
    refine ⟨F u,⟨H.smooth_shift hu',hv',hw',?_⟩,H.out u⟩
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
    · exact hprev j (Finset.mem_range.mpr hlt)
    intro x hx
    have hj : atPoint k (F u) c d x = jet k (addFamily (inCharts g c d) Z u) (c.val x) :=
      funext fun a => ((he x hx u hu').iteratedFDeriv ℝ a.val).eq_of_nhds
    rw [show atPoint k (F u) (C.chart (A.src j)) (D.chart (A.dst j)) x = _ from hj]
    exact hu _ (hi x hx)
  · refine ⟨g,⟨hg,hv,hw,?_⟩,fun _ _ => rfl⟩
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
    · exact old j hlt
    · exact fun x hx => (h ⟨x,hx⟩).elim

end Gromov.Curved.Atlas
end
