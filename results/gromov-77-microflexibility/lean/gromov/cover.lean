module

public import gromov.patch
public import Mathlib.Topology.ShrinkingLemma

@[expose] public section

/-! Locally finite compact coordinate sets with a second layer of
compact neighborhoods. Strong openness in the original Whitney windows. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Universal

namespace Gromov.Targets

structure Cover (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (R n) M] where
  chart : ℕ → Chart n M
  K : ℕ → Set M
  L : ℕ → Set M
  compact : ∀ i, IsCompact (K i)
  large : ∀ i, IsCompact (L i)
  nested : ∀ i, K i ⊆ interior (L i)
  inside : ∀ i, L i ⊆ (chart i).val.source
  localFinite : LocallyFinite L
  covers : ∀ p : M, ∃ i, p ∈ interior (K i)

namespace Cover

variable {n q k : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]

theorem exists_cover (n : ℕ) (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (R n) M] : Nonempty (Cover n M) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (R n) M
  choose D hd hx hs using fun x : M =>
    exists_compact_subset (chartAt (R n) x).open_source (mem_chart_source (R n) x)
  obtain ⟨S,hS,he⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x => interior (D x)) (fun _ => isOpen_interior)
  have hc : ∀ p : M, ∃ x ∈ S, p ∈ interior (D x) := by
    intro p
    have hh := he ▸ (mem_iUnion.mpr ⟨p,hx p⟩ : p ∈ ⋃ i, interior (D i))
    obtain ⟨x,hx⟩ := mem_iUnion.mp hh
    obtain ⟨hxS,hpx⟩ := mem_iUnion.mp hx
    exact ⟨x,hxS,hpx⟩
  obtain ⟨w,hw,_⟩ := hc (Classical.arbitrary M)
  obtain ⟨u,hu⟩ := hS.exists_eq_range ⟨w,hw⟩
  have hcov : ⋃ i, interior (D (u i)) = univ := by
    apply eq_univ_of_forall
    intro p
    obtain ⟨x,hx',hp⟩ := hc p
    rw [hu] at hx'
    obtain ⟨i,rfl⟩ := hx'
    exact mem_iUnion.mpr ⟨i,hp⟩
  obtain ⟨V,ho,hv,hl,hsub⟩ := precise_refinement _ (fun _ => isOpen_interior) hcov
  obtain ⟨W,hwc,hwo,hws⟩ := exists_iUnion_eq_closure_subset ho hl.point_finite hv
  have hvd (i : ℕ) : closure (V i) ⊆ D (u i) :=
    closure_minimal ((hsub i).trans interior_subset) (hd _).isClosed
  have hvk (i : ℕ) := (hd _).of_isClosed_subset isClosed_closure (hvd i)
  refine ⟨⟨fun i => ⟨chartAt (R n) (u i),chart_mem_atlas _ _⟩,
    fun i => closure (W i),fun i => closure (V i),?_,hvk,?_,?_,hl.closure,?_⟩⟩
  · intro i
    exact (hvk i).of_isClosed_subset isClosed_closure ((hws i).trans subset_closure)
  · intro i
    exact (hws i).trans (interior_maximal subset_closure (ho i))
  · exact fun i => (hvd i).trans (hs _)
  · intro p
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hwc.symm ▸ mem_univ p : p ∈ ⋃ i, W i)
    exact ⟨i,interior_maximal subset_closure (hwo i) hi⟩

variable (C : Cover n M)

lemma small_inside (i : ℕ) : C.K i ⊆ (C.chart i).val.source :=
  (C.nested i).trans (interior_subset.trans (C.inside i))

lemma small_finite : LocallyFinite C.K :=
  C.localFinite.subset fun i => (C.nested i).trans interior_subset

def goodAt (b : RingX n q) (k : ℕ) (X : M → R q) (i : ℕ) : Prop :=
  Fits ((C.chart i).val '' C.K i) (localMap X (C.chart i)) b k

def admissible (b : RingX n q) (k : ℕ) : Set (M → R q) :=
  {X | SmoothMap n X ∧ ∀ i, C.goodAt b k X i}

def window (k : ℕ) (ε : ℕ → ℝ) (hp : ∀ i, 0 < ε i) : Window n M :=
  ⟨k,C.chart,C.K,C.compact,C.small_inside,C.small_finite,ε,hp⟩

lemma compact_image (i : ℕ) : IsCompact ((C.chart i).val '' C.K i) :=
  (C.compact i).image_of_continuousOn ((C.chart i).val.continuousOn.mono (C.small_inside i))

lemma patch_image {X : M → R q} (hX : SmoothMap n X) (i : ℕ) :
    OnPatch ((C.chart i).val '' C.K i) (localMap X (C.chart i)) := by
  rintro ⟨_,x,hx,rfl⟩
  exact (hX _).contDiffAt ((C.chart i).val.open_target.mem_nhds
    ((C.chart i).val.map_source (C.small_inside i hx)))

theorem strong_open (b : RingX n q) (k : ℕ) (X : M → R q) (hX : X ∈ C.admissible b k) :
    ∃ w : Window n M, ∀ Y, SmoothMap n Y →
      Close w (localMap X) (localMap Y) → Y ∈ C.admissible b k := by
  choose ε hε he using fun i => fits_tolerance (C.compact_image i)
    (C.patch_image hX.1 i) (hX.2 i)
  refine ⟨C.window k ε hε,fun Y hY hh => ⟨hY,fun i => he i _ ?_⟩⟩
  rintro _ ⟨p,hp,rfl⟩
  exact hh i p hp

end Cover
end Gromov.Targets
end
