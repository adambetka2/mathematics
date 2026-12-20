module

public import gromov.top_sets

@[expose] public section

/-! Refinement by n+1 families of disjoint compact sets. The charts are inherited. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Patching

variable {n q k : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
  {C : Cover n M} {ρ : Partition n M} {p : M}

def names (i : ℕ) : Finset ℕ := (Encodable.decode i : Option (Finset ℕ)).getD ∅

lemma names_encode (A : Finset ℕ) : names (Encodable.encode A) = A := by
  simp [names,Encodable.encodek]

def parent (i : ℕ) : ℕ := if h : (names i).Nonempty then (names i).min' h else 0
def color (i : ℕ) : ℕ := (names i).card

def ranked (ρ : Partition n M) (z : R (n+2)) (i : ℕ) : Set M :=
  {p | Encodable.encode (names i) = i ∧ (names i).Nonempty ∧
    color i ≤ n+1 ∧ p ∈ front ρ z (names i)}

lemma ranked_open (ρ : Partition n M) (z : R (n+2)) (i : ℕ) : IsOpen (ranked ρ z i) := by
  refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
  filter_upwards [(front_open ρ z (names i)).eventually_mem hp.2.2.2] with _ hx
  exact ⟨hp.1,hp.2.1,hp.2.2.1,hx⟩

lemma ranked_inside (hρ : Inside ρ C) (z : R (n+2)) (i : ℕ) :
    ranked ρ z i ⊆ C.K (parent i) := by
  intro p hp
  have hi : parent i ∈ names i := by
    rw [parent,dite_eq_left hp.2.1]
    exact Finset.min'_mem _ _
  exact interior_subset (hρ.mem (front_sub hp.2.2.2 hi))

lemma ranked_sep {i j : ℕ} (h : i ≠ j) (he : color i = color j)
    (ρ : Partition n M) (z : R (n+2)) : Disjoint (ranked ρ z i) (ranked ρ z j) := by
  refine disjoint_left.mpr fun p hi hj => h ?_
  exact hi.1.symm.trans ((congrArg Encodable.encode
    (front_unique hi.2.2.2 hj.2.2.2 he)).trans hj.1)

lemma ranked_finite (ρ : Partition n M) (z : R (n+2)) : LocallyFinite (ranked ρ z) := by
  intro p
  refine ⟨{y | ρ.fintsupport y ⊆ ρ.fintsupport p},ρ.eventually_fintsupport_subset p,?_⟩
  apply ((ρ.fintsupport p).powerset.finite_toSet.image Encodable.encode).subset
  rintro i ⟨y,hy,h⟩
  exact ⟨names i,Finset.mem_powerset.mpr (Finset.Subset.trans (front_sub hy.2.2.2) h),hy.1⟩

structure Refinement (C D : Cover n M) : Prop where
  chart : ∀ i, D.chart i = C.chart (parent i)
  inside : ∀ i, D.L i ⊆ C.K (parent i)
  height : ∀ i, (D.L i).Nonempty → color i ≤ n+1
  separate : ∀ {i j : ℕ}, i ≠ j → color i = color j → Disjoint (D.L i) (D.L j)

variable [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ,R n) ∞ M]

theorem refine_cover (C : Cover n M) : ∃ D : Cover n M, Refinement C D := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (R n) M
  obtain ⟨ρ,hρ⟩ := C.split
  obtain ⟨z,hz⟩ := untie hρ
  have hu : ⋃ i, ranked ρ z i = univ := by
    apply eq_univ_of_forall
    intro p
    obtain ⟨A,hA,hc,h⟩ := front_cover ρ z hz p
    exact mem_iUnion.mpr ⟨Encodable.encode A,by simpa [ranked,color,names_encode,hA,hc]⟩
  have hf := ranked_finite ρ z
  obtain ⟨V,hv,hvo,hi⟩ := exists_iUnion_eq_closure_subset (ranked_open ρ z) hf.point_finite hu
  have hl : LocallyFinite V := hf.subset fun i => subset_closure.trans (hi i)
  obtain ⟨W,hw,hwo,hj⟩ := exists_iUnion_eq_closure_subset hvo hl.point_finite hv
  have sub (i) := (hi i).trans (ranked_inside hρ z i)
  have hc (i) := (C.compact _).of_isClosed_subset isClosed_closure (sub i)
  let D : Cover n M :=
    ⟨C.chart ∘ parent,fun i => closure (W i),fun i => closure (V i),
      fun i => (hc i).of_isClosed_subset isClosed_closure ((hj i).trans subset_closure),
      hc,fun i => (hj i).trans (interior_maximal subset_closure (hvo i)),
      fun i => (sub i).trans (C.small_inside _),hl.closure,by
        intro p
        obtain ⟨i,hp⟩ := mem_iUnion.mp (hw.symm ▸ mem_univ p : p ∈ ⋃ i, W i)
        exact ⟨i,interior_maximal subset_closure (hwo i) hp⟩⟩
  refine ⟨D,fun _ => rfl,sub,?_,fun {i j} hij he => (ranked_sep hij he ρ z).mono (hi i) (hi j)⟩
  rintro i ⟨p,hp⟩
  exact (hi i hp).2.2.1

end Gromov.Patching
end
