module

public import Gromov.EqualMetrics.CommonChords

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology

namespace Gromov.EqualMetrics.Folding

variable {n q k : ℕ}
open Set Gromov.Targets
open scoped Manifold ContDiff
variable {T J : Type} [Fintype T] [Fintype J] {d : ℕ}


variable {S : Set (A T)} {B : Set (Set (A T))}
    {Z : Shift T → A T} {W : Set (Shift T)}

def Near (B : Set (Set (A T))) (z : A T) :=
  {y | Compatible B y z ∧ dist z y < 1}

lemma near_open (hB : B.Finite) (hc : ∀ U ∈ B, IsClosed U) (z : A T) :
    IsOpen (Near B z) :=
  (compatible_open hB hc z).inter (isOpen_lt (continuous_const.dist continuous_id) continuous_const)

lemma rich_sample (hB : B.Finite) (hc : ∀ U ∈ B, IsClosed U) (hs : IsCompact S) :
    ∃ (J : Type) (_ : Fintype J) (u v : J → A T),
      (∀ y ∈ S, ∃ i, y ∈ Near B (u i)) ∧ ∀ y, Reaches u v
        (fun i => Compatible B y (u i) ∧ Compatible B y (v i)) y := by
  classical
  obtain ⟨I,ht,a,b,he⟩ := sample B hB
  have hh : S ⊆ ⋃ z, Near B z :=
    fun z _ => mem_iUnion.mpr ⟨z,fun _ _ h => h,by simp⟩
  obtain ⟨s,hs⟩ := hs.elim_finite_subcover (Near B) (near_open hB hc) hh
  refine ⟨I ⊕ s,inferInstance,Sum.elim a Subtype.val,Sum.elim b Subtype.val,?_,?_⟩
  · intro y hy
    obtain ⟨z,hz,hy'⟩ := mem_iUnion₂.mp (hs hy)
    exact ⟨Sum.inr ⟨z,hz⟩,hy'⟩
  · intro y
    obtain ⟨j,L,hL,hj⟩ := he y
    refine ⟨Sum.inl j,Sum.inl '' L,?_,Submodule.span_mono ?_ hj⟩
    · rintro _ ⟨i,hi,rfl⟩
      exact hL i hi
    · rintro _ ⟨i,hi,rfl⟩
      exact ⟨Sum.inl i,mem_image_of_mem _ hi,rfl⟩

structure Scheme (T J : Type) [Fintype T] (B : Set (Set (A T))) (Z : Shift T → A T)
    (W : Set (Shift T)) [Fintype J] where
  u : J → A T
  v : J → A T
  r : J → Shift T → ℝ
  β : J → Shift T → ℝ
  smooth_r : ∀ i, ContDiff ℝ ∞ (r i)
  smooth_β : ∀ i, ContDiff ℝ ∞ (β i)
  pos_r : ∀ i x, 0 ≤ r i x
  pos_β : ∀ i x, 0 ≤ β i x
  total : ∀ x ∈ W, ∑ i, r i x = 1
  near : ∀ i x, r i x ≠ 0 → Z x ∈ Near B (u i)
  live : ∀ i x, β i x ≠ 0 → Compatible B (Z x) (u i) ∧ Compatible B (Z x) (v i)
  reaches : ∀ x ∈ W, Reaches u v (fun i => β i x ≠ 0) (Z x)

lemma scheme_exists (hB : B.Finite) (hc : ∀ U ∈ B, IsClosed U) (hw : IsCompact W)
    (hz : Continuous Z) :
    ∃ (J : Type) (_ : Fintype J), Nonempty (Scheme T J B Z W) := by
  classical
  obtain ⟨J,t,u,v,hn,hr⟩ := rich_sample hB hc (hw.image hz)
  let N (i : J) := Z ⁻¹' Near B (u i)
  have he : W ⊆ ⋃ i, N i := fun w h => mem_iUnion.mpr (hn _ (mem_image_of_mem _ h))
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,Shift T) hw.isClosed N
    (fun i => (near_open hB hc _).preimage hz) he
  let L (i : J) := {w | Compatible B (Z w) (u i) ∧ Compatible B (Z w) (v i)}
  have hl (i : J) : IsOpen (L i) :=
    ((compatible_open hB hc _).inter (compatible_open hB hc _)).preimage hz
  choose β hβ hd hp using fun i => (hl i).exists_contDiff_support_eq (n := ⊤)
  have hi (i : J) (w : Shift T) : β i w ≠ 0 ↔ w ∈ L i :=
    show w ∈ Function.support (β i) ↔ _ by rw [hβ]
  refine ⟨J,t,⟨⟨u,v,fun i => ρ i,β,fun i => contMDiff_iff_contDiff.mp (ρ i).contMDiff,hd,
    ρ.nonneg,fun i w => (hp i (mem_range_self w)).1,?_,?_,fun i w => (hi i w).mp,?_⟩⟩⟩
  · intro w hw
    rw [← finsum_eq_sum_of_fintype]
    exact ρ.sum_eq_one hw
  · intro i w h
    exact hρ i (subset_closure (s := Function.support (ρ i)) h)
  · intro w _
    obtain ⟨j,I,hI,hj⟩ := hr (Z w)
    exact ⟨j,I,fun i h => (hi i w).mpr (hI i h),hj⟩

lemma pieces {f : Fin k → A T → A (Fin q)} (h : ∀ a, Tiled (f a) S) :
    ∃ B : Set (Set (A T)), B.Finite ∧ (∀ U ∈ B, IsClosed U) ∧
      ∀ a, ∀ y ∈ S, ∀ z z', Compatible B y z → Compatible B y z' →
        dist (f a z) (f a z') = dist z z' := by
  choose L hl hp hc using h
  refine ⟨⋃ a, L a,finite_iUnion hl,?_,?_⟩
  · intro U hU
    obtain ⟨a,ha⟩ := mem_iUnion.mp hU
    exact (hp a U ha).2.1.isClosed
  · intro a y hy z z' hz hz'
    obtain ⟨U,hU,hy⟩ := hc a y hy
    have hu : U ∈ ⋃ a, L a := mem_iUnion.mpr ⟨a,hU⟩
    exact (hp a U hU).2.2 z (hz U hu hy) z' (hz' U hu hy)

end Gromov.EqualMetrics.Folding
end
